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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceHoldSource
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Duplicate.DuplicateTotalCapSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.DuplicateEpoch
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has

import TcpLayer.Effect.Arrive.ArriveAckWith
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckCong

open TcpLayerArrive (ok_inj)

section AckCold

open TcpLayerArrive (bind_ok_inv)
open TcpLayerTopDataGeneralGoReactCong (DupQuiet duplicate_quiet)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The ACK check on the same-ACK slice when the recovery state is kept
(`hkept`: no SACK entry into fast recovery): `same_ack_congestion`'s quiet
branch, with the duplicate stage's values on the returned row. -/
theorem same_ack_quiet_cong (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hcms : TcpLayerTopInv.ColdMaskSound c)
    (hfloor : seq.CYCLE.val ≤ c.send.una.val) (hceil : c.send.max.val ≤ seq.LIMIT.val)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {a : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok a)
    (hle : a.val ≤ c.send.una.val)
    (hkept : c2.congestion.recovery = c.congestion.recovery) :
    ∃ cg : congestion.Congestion,
      TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion cg ∧
      (cg.round_end = c.congestion.round_end ∨ cg.round_end = c.send.max) ∧
      (a = c.send.una → c.send.iss.val < c.send.una.val → (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window) →
        ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una → DupQuiet cg c2.congestion) ∧
      ((a = c.send.una → c.send.iss.val < c.send.una.val → ¬ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window)) →
        c2.congestion = { cg with cwnd := c2.congestion.cwnd } ∧
          c2.congestion.cwnd.val ≤ cg.cwnd.val) ∧
      (¬ (a = c.send.una ∧ seg.text = 0#usize ∧
        ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = seg.window ∧
        TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una) →
        TcpLayerTopDataGeneralGoReactCong.ColdFrame c c2) := by
  obtain ⟨cg, c3, hframe, hround, hdupq, hnodup, hentry, _⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion lwE hsacked hlim hwf hcms hfloor hceil
      hopen hgo hlift hle
  have hquiet : c2.congestion = c3 ∧
      (¬ (a = c.send.una ∧ seg.text = 0#usize ∧
        ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = seg.window ∧
        TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una) →
        TcpLayerTopDataGeneralGoReactCong.ColdFrame c c2) := by
    rcases hentry with h | ⟨r3, haeq, ⟨-, -, -, pcong, -⟩, entered, -⟩
    · exact h
    · exfalso
      obtain ⟨enone, -, -, -, efast, -⟩ := entered
      rw [pcong] at enone
      rw [efast] at hkept
      have hcg : cg.recovery = .Fast := by rw [hframe.recovery_kept]; exact hkept.symm
      by_cases issued : c.send.iss.val < c.send.una.val
      · by_cases hd : seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
            c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
            c.last_rx_ack_window = seg.window
        · have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una :=
            fun g => g.1 hcg
          have e := congrArg congestion.Congestion.recovery (hdupq haeq issued hd hng).1
          rw [enone, hcg] at e; cases e
        · have e := congrArg congestion.Congestion.recovery (hnodup (fun _ _ => hd)).1
          rw [enone, hcg] at e; cases e
      · have e := congrArg congestion.Congestion.recovery
          (hnodup (fun _ acknowledged => (issued acknowledged).elim)).1
        rw [enone, hcg] at e; cases e
  obtain ⟨same, hcold⟩ := hquiet
  refine ⟨cg, hframe, hround, fun ha issued hd hg => ?_, fun hd => ?_, hcold⟩
  · rw [same]; exact hdupq ha issued hd hg
  · rw [same]; exact hnodup hd

/-- `round_end` and the cold send fields through the ACK check on the same-ACK
slice, when the recovery state is kept (`hkept`: no SACK entry into fast
recovery). Read from `same_ack_quiet_cong`. -/
theorem same_ack_round_cold (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hcms : TcpLayerTopInv.ColdMaskSound c)
    (hfloor : seq.CYCLE.val ≤ c.send.una.val) (hceil : c.send.max.val ≤ seq.LIMIT.val)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {a : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok a)
    (hle : a.val ≤ c.send.una.val)
    (hkept : c2.congestion.recovery = c.congestion.recovery) :
    ∃ cg : congestion.Congestion,
      TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion cg ∧
      (cg.round_end = c.congestion.round_end ∨ cg.round_end = c.send.max) ∧
      ((a = c.send.una ∧ seg.text = 0#usize ∧
          ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val) →
        (c.has_rx_ack_window = true → c.last_rx_ack_window = seg.window →
          ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una) →
        c2.congestion.round_end = cg.round_end ∧ ColdKeep c c2) ∧
      (¬ (a = c.send.una ∧ seg.text = 0#usize ∧
          ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val) →
        c2.congestion.round_end = cg.round_end ∧ ColdKeep c c2) := by
  obtain ⟨cg, hframe, hround, hdupq, hnodup, hcold⟩ :=
    same_ack_quiet_cong lwE hsacked hlim hwf hcms hfloor hceil hopen hgo hlift hle hkept
  have keep (A : Prop) (hA : A → ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una)
      (hdA : a = c.send.una → (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = seg.window) → A) :
      c2.congestion.round_end = cg.round_end ∧ ColdKeep c c2 := by
    refine ⟨?_, ?_⟩
    · by_cases ha : a = c.send.una
      · by_cases issued : c.send.iss.val < c.send.una.val
        · by_cases hd : seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
              c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
              c.last_rx_ack_window = seg.window
          · rw [(hdupq ha issued hd (hA (hdA ha hd))).1]
          · rw [(hnodup (fun _ _ => hd)).1]
        · rw [(hnodup (fun _ acknowledged => (issued acknowledged).elim)).1]
      · rw [(hnodup (fun ack _ => absurd ack ha)).1]
    · obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := hcold (fun ⟨ack, empty, fin, flight, window, recent, guard⟩ =>
      hA (hdA ack ⟨empty, fin, flight, window, recent⟩) guard)
      exact ⟨k3, k4, k5, k6, k1, k2⟩
  refine ⟨cg, hframe, hround, fun hB hg => ?_, fun hB => ?_⟩
  · exact keep (c.has_rx_ack_window = true ∧ c.last_rx_ack_window = seg.window)
      (fun h => hg h.1 h.2) (fun _ h => ⟨h.2.2.2.1, h.2.2.2.2⟩)
  · exact keep False (fun h => h.elim) (fun ack h => hB ⟨ack, h.1, h.2.1, h.2.2.1⟩)

end AckCold

section AckFirst

open TcpLayerArrive (bind_ok_inv)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoReactCong (ColdFrame ColdFrame.of_eq handle_ece_round_cold
  after_ack_cong_with_epoch SackEntryCong) in
/-- The ACK check on an ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING or
LAST-ACK row whose segment acknowledges SND.UNA, split at `duplicate` and the SACK entry check: `self2` is the row after the
SACK and ECN-Echo steps (congestion only lowered, `round_end` kept or at
SND.MAX, the cold send fields `cong_sync` reads kept, SND.UNA, SND.MAX and the
window heard kept), `self3` is the duplicate stage's row
(`TcpEffect.DuplicateStage`), `self4` is `self3` or its SACK entry into fast recovery,
and the returned row has `self4`'s cold send state and congestion state.
Read from the translated `arrive_ack_with`. -/
theorem same_ack_walk (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hcms : TcpLayerTopInv.ColdMaskSound c)
    (hfloor : seq.CYCLE.val ≤ c.send.una.val) (hceil : c.send.max.val ≤ seq.LIMIT.val)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok c.send.una) :
    ∃ (self2 self3 self4 : conn.Conn B E) (ece newSack : Bool),
      TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
      (self2.congestion.round_end = c.congestion.round_end ∨
        self2.congestion.round_end = c.send.max) ∧
      TcpLayerTopDataGeneralGoReactCong.ColdFrame c self2 ∧ self2.send.una = c.send.una ∧
      self2.send.max = c.send.max ∧
      (self2.send.iss = c.send.iss ∧ self2.send.fin = c.send.fin ∧
        self2.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment) ∧
      self2.has_rx_ack_window = c.has_rx_ack_window ∧
      self2.last_rx_ack_window = c.last_rx_ack_window ∧
      TcpEffect.DuplicateStage iR iM eR eM c self2 self3 seg c.send.una ece newSack ∧
      ((∃ dups mask, self4 = { self3 with
          incarnation := { self3.incarnation with
            cold_mask := mask,
            send_cold := { self3.send_cold with sack_dups := dups } } }) ∨
        ∃ r3, TcpEffect.EnterSackDupStep iR iM eR eM self3 newSack r3 ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            r3 r3.sacked self4.congestion) ∧
      c2.send_cold = self4.send_cold ∧ c2.congestion = self4.congestion ∧
      ((c.cc.cubic.epoch_active = true →
        c.settings.algorithm = .Cubic ∧ c.congestion.recovery ≠ .Fast) →
        c2.cc.cubic.epoch_active = true →
        c2.cc.cubic = c.cc.cubic ∧ c2.congestion.cwnd = c.congestion.cwnd ∧
        c2.congestion.recovery = c.congestion.recovery) := by
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases hopen with state | state | state | state | state | state <;> rw [state] <;> exact nofun
  obtain ⟨_, newSack, ece, self1, self2, self3, self4, last, sackStep, eceStep, stage, entryStep, tail,
      after⟩ := TcpLayerArrive.accept_ack_unadvanced
    (TcpEffect.accept_of_go_not_due iR iM eR eM hgo hlift (fun due => Nat.lt_irrefl _ due.2)).1
    notTimeWait (Nat.le_refl _)
  -- the SACK step keeps the congestion state, the window heard, SND.UNA and SND.MAX
  have hself1 : self1.congestion = c.congestion ∧ self1.has_rx_ack_window = c.has_rx_ack_window ∧
      self1.last_rx_ack_window = c.last_rx_ack_window ∧ self1.send.una = c.send.una ∧
      self1.send.max = c.send.max ∧ self1.cc = c.cc ∧ self1.agreed.ecn = c.agreed.ecn ∧
      self1.state = c.state ∧ self1.settings = c.settings ∧
      self1.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      self1.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
      TcpLayerTopInv.ColdMaskSound self1 ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked (self1.send.una.val + 1) self1.send.max.val ∧
      ColdFrame c self1 := by
    obtain ⟨_, _, _, _, rfl, board, sound⟩ :=
      TcpLayerTopCloseArriveAckSpec.sack_step_row lwE sackStep hsacked hlim
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sound hcms, board,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hwf1 : TcpLayerTopInv.CongestionWf self1.congestion self1.cc.cubic := by
    rw [hself1.1, hself1.2.2.2.2.2.1]; exact hwf
  obtain ⟨-, -, -, -, -, -, -, -, s1set, s1pls, s1ple, s1cms, s1runs, s1cold⟩ := id hself1
  have eceEpoch :
      self2.cc.cubic.epoch_active = false ∨
        (self2.cc.cubic = c.cc.cubic ∧
          (c.settings.algorithm = .Cubic → self2.congestion.cwnd = c.congestion.cwnd)) := by
    have e1 : self1.cc = c.cc := hself1.2.2.2.2.2.1
    have cwnd : self1.congestion.cwnd = c.congestion.cwnd :=
      congrArg congestion.Congestion.cwnd hself1.1
    cases eceStep with
    | ece _ _ h2 =>
      have native := TcpLayerTopDataGeneralGoReactCong.handle_ece_epoch h2
      rwa [e1, cwnd, s1set] at native
    | plain => exact Or.inr ⟨congrArg conn.Cc.cubic e1, fun _ => cwnd⟩
  -- the ECN-Echo step: only lowers the congestion state
  have hself2 : TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
      self2.has_rx_ack_window = c.has_rx_ack_window ∧
      self2.last_rx_ack_window = c.last_rx_ack_window ∧ self2.send.una = c.send.una ∧
      self2.send.max = c.send.max ∧
      self2.state = c.state ∧ self2.settings = c.settings ∧
      self2.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      self2.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
      TcpLayerTopInv.ColdMaskSound self2 ∧
      TcpLayerSackInv.RunsInv lwE self2.sacked (self2.send.una.val + 1) self2.send.max.val ∧
      TcpLayerTopInv.CongestionWf self2.congestion self2.cc.cubic ∧
      (self2.congestion.round_end = c.congestion.round_end ∨
        self2.congestion.round_end = c.send.max) ∧ ColdFrame c self2 := by
    cases eceStep with
    | ece _ _ h2 =>
      have hround := handle_ece_round_cold hwf1.1 h2
      obtain ⟨cm, tm, cg, ecn', cb, hrun, hwf2, -, hsound, -, -, -, -, -, -, -, -, -, hframe⟩ :=
        TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM self1 hwf1
      rw [hrun] at h2
      obtain rfl := ok_inj h2
      have h1c : self1.incarnation.congestion = c.congestion := hself1.1
      rw [h1c] at hframe
      have h1c' : self1.congestion = c.congestion := hself1.1
      rw [h1c', hself1.2.2.2.2.1] at hround
      exact ⟨hframe, hself1.2.1, hself1.2.2.1, hself1.2.2.2.1, hself1.2.2.2.2.1,
        hself1.2.2.2.2.2.2.2.1, s1set, s1pls, s1ple, hsound s1cms, s1runs, hwf2, hround.1,
        s1cold.trans (ColdFrame.of_eq hround.2.1)⟩
    | plain =>
      exact ⟨by rw [hself1.1]; exact TcpLayerTopCloseArriveAckSpec.EceAckFrame.refl _, hself1.2.1,
        hself1.2.2.1, hself1.2.2.2.1, hself1.2.2.2.2.1,
        hself1.2.2.2.2.2.2.2.1, s1set, s1pls, s1ple, s1cms, s1runs, hwf1,
        Or.inl (congrArg congestion.Congestion.round_end hself1.1), s1cold⟩
  obtain ⟨hframe, hhas, hlast, huna, hmax, -, s2set, s2pls, s2ple, s2cms, s2runs,
    s2wf, s2round, s2cold⟩ := hself2
  have hkeep1 : self1.send.iss = c.send.iss ∧ self1.send.fin = c.send.fin ∧
      self1.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment := by
    obtain ⟨_, _, _, _, rfl, -⟩ :=
      TcpLayerTopCloseArriveAckSpec.sack_step_row lwE sackStep hsacked hlim
    exact ⟨rfl, rfl, rfl⟩
  have hkeep2 : self2.send.iss = c.send.iss ∧ self2.send.fin = c.send.fin ∧
      self2.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment := by
    cases eceStep with
    | ece _ _ h2 =>
      have hf := TcpLayerArrive.handle_ece_frame iR iM eR eM _ _ h2
      have hc := (handle_ece_round_cold hwf1.1 h2).2.1
      have hs : self2.send = self1.send := hf.2.2
      exact ⟨by rw [hs]; exact hkeep1.1, by rw [hs]; exact hkeep1.2.1,
        by rw [hc]; exact hkeep1.2.2⟩
    | plain => exact hkeep1
  have hmss2 : self2.congestion.mss.val ≤ 65535 := by rw [hframe.mss_kept]; exact hwf.1
  -- the duplicate stage's row against the row the ACK check started from
  have hstage : self3.congestion.mss.val ≤ 65535 ∧ self3.settings = c.settings := by
    rcases stage with ⟨at_una, h3⟩ | ⟨rfl, _⟩
    · have hlt : self2.send.una.val < self2.send.max.val := by rw [huna, hmax]; exact at_una.2.1
      obtain ⟨cm, rs, cg', ka, ecn', sc, cb, hrun, hwf3, -⟩ :=
        TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec iR iM eR eM lwE self2 seg
          _ newSack s2cms s2runs (by rw [huna]; exact hfloor) hlt (by rw [hmax]; exact hceil) s2wf
      rw [hrun] at h3
      obtain rfl := ok_inj h3
      exact ⟨hwf3.1, s2set⟩
    · exact ⟨hmss2, s2set⟩
  -- the SACK entry check, then the rest of the ACK check, which keeps the congestion state
  -- and the scoreboard
  have hentry : self4.state = self3.state ∧ self4.sacked = self3.sacked ∧
      ((∃ dups mask, self4 = { self3 with
          incarnation := { self3.incarnation with
            cold_mask := mask,
            send_cold := { self3.send_cold with sack_dups := dups } } }) ∨
        ((∃ r3, TcpEffect.EnterSackDupStep iR iM eR eM self3 newSack r3 ∧
            TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
              r3 r3.sacked self4.congestion) ∧
          (self4.cc.cubic.epoch_active = false ∨
            (self3.settings.algorithm = .Reno ∧ self4.cc.cubic = self3.cc.cubic)))) := by
    rcases entryStep with rfl | ⟨-, -, h4⟩
    · exact ⟨rfl, rfl, Or.inl ⟨self4.send_cold.sack_dups, self4.cold_mask, rfl⟩⟩
    · obtain ⟨row1, dupStep, ksacked, -, -, kstate, kout⟩ :=
        TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong_with_epoch hstage.1 h4
      rcases kout with kout | ⟨ksec, kep⟩
      · obtain ⟨dups0, mask0, hrow1⟩ := dupStep.exists_shape
        rw [kout, hrow1]
        exact ⟨rfl, rfl, Or.inl ⟨dups0, mask0, rfl⟩⟩
      · exact ⟨kstate, ksacked, Or.inr ⟨⟨row1, dupStep, ksec⟩, kep⟩⟩
  have hentryCong := hentry.2.2.imp_right And.left
  have hentryEpoch := hentry.2.2.imp_right And.right
  have hrest : c2.congestion = self4.congestion ∧ c2.sacked = self4.sacked ∧
      c2.send_cold = self4.send_cold ∧ c2.cc = self4.cc := by
    obtain ⟨congestion, sacked, cold, control⟩ := after_ack_cong_with_epoch after
    exact ⟨congestion.trans (congrArg (·.congestion) tail.1), sacked.trans (congrArg (·.sacked) tail.1),
      cold.trans (congrArg (·.send_cold) tail.1), control.trans (congrArg (·.cc) tail.1)⟩
  have finish
      (duplicateStep : self3.cc.cubic.epoch_active = false ∨
        (self3.cc.cubic = self2.cc.cubic ∧ (self2.settings.algorithm = .Cubic →
          self3.congestion.recovery = self2.congestion.recovery ∧
          (self2.congestion.recovery ≠ .Fast → self3.congestion.cwnd = self2.congestion.cwnd))))
      (before : c.cc.cubic.epoch_active = true →
        c.settings.algorithm = .Cubic ∧ c.congestion.recovery ≠ .Fast)
      (active : c2.cc.cubic.epoch_active = true) :
      c2.cc.cubic = c.cc.cubic ∧ c2.congestion.cwnd = c.congestion.cwnd ∧
      c2.congestion.recovery = c.congestion.recovery := by
    have active4 : self4.cc.cubic.epoch_active = true := by
      rw [hrest.2.2.2] at active
      exact active
    have epoch4 : self4.cc.cubic = self3.cc.cubic := by
      rcases hentryEpoch with ⟨_, _, h4eq⟩ | stopped | ⟨_, eq⟩
      · rw [h4eq]
      · rw [stopped] at active4
        cases active4
      · exact eq
    have active3 : self3.cc.cubic.epoch_active = true := by rwa [← epoch4]
    obtain ⟨epoch3, congestion3⟩ := duplicateStep.resolve_left (by
      intro stopped; rw [stopped] at active3; cases active3)
    have active2 : self2.cc.cubic.epoch_active = true := by rwa [← epoch3]
    obtain ⟨epoch2, cwnd2⟩ := eceEpoch.resolve_left (by
      intro stopped; rw [stopped] at active2; cases active2)
    have active0 : c.cc.cubic.epoch_active = true := by rwa [← epoch2]
    obtain ⟨cubic, notFast⟩ := before active0
    have same4 : self4.congestion = self3.congestion := by
      rcases hentryEpoch with ⟨_, _, h4eq⟩ | stopped | ⟨reno, _⟩
      · rw [h4eq]
      · rw [stopped] at active4
        cases active4
      · rw [hstage.2, cubic] at reno
        cases reno
    have algo2 : self2.settings.algorithm = .Cubic := by rw [s2set, cubic]
    obtain ⟨recovery3, cwnd3⟩ := congestion3 algo2
    have recovery2 : self2.congestion.recovery = c.congestion.recovery := hframe.recovery_kept
    refine ⟨(congrArg conn.Cc.cubic hrest.2.2.2).trans (epoch4.trans (epoch3.trans epoch2)), ?_, ?_⟩
    · rw [hrest.1, same4, cwnd3 (by rw [recovery2]; exact notFast), cwnd2 cubic]
    · rw [hrest.1, same4, recovery3, recovery2]
  refine ⟨self2, self3, self4, _, newSack, hframe, s2round, s2cold, huna, hmax, hkeep2, hhas,
    hlast, stage, hentryCong, hrest.2.2.1, hrest.1, finish ?_⟩
  rcases stage with ⟨_, run⟩ | ⟨same, _⟩
  · exact duplicate_epoch hmss2 run
  · rw [same]; exact Or.inr ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩

/-- An accepted same or older ACK cannot start an epoch or alter an epoch it
leaves active. -/
theorem same_or_older_ack_epoch
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    {ack : U64} (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (noAdvance : ack.val ≤ c.send.una.val) (active : c2.cc.cubic.epoch_active = true) :
    c2.cc.cubic = c.cc.cubic ∧ c2.congestion.cwnd = c.congestion.cwnd ∧
    c2.congestion.recovery = c.congestion.recovery := by
  have before (epoch : c.cc.cubic.epoch_active = true) :
      c.settings.algorithm = .Cubic ∧ c.congestion.recovery ≠ .Fast := by
    have sync := matched.cubic_sync
      (by rcases state with h | h | h | h | h | h <;> rw [h] <;> trivial)
      (by rcases state with h | h | h | h | h | h <;> rw [h] <;> exact nofun) epoch
    exact ⟨sync.2.1, sync.2.2.1⟩
  have limit := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have floor := Nat.le_trans env.iss_lo env.iss_le_una
  by_cases same : ack = c.send.una
  · subst ack
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, epoch⟩ :=
      same_ack_walk lwE env.sacked limit env.cong env.cold floor
        (Nat.le_of_lt env.max_lim) state run lifted
    exact epoch before active
  · have strict : ack.val < c.send.una.val :=
      Nat.lt_of_le_of_ne noAdvance (fun eq => same (UScalar.eq_of_val_eq eq))
    obtain ⟨_, _, _, _, _, _, _, _, _, epoch, -⟩ :=
      TcpLayerTopDataGeneralGoReactCong.same_ack_congestion lwE env.sacked limit
        env.cong env.cold floor (Nat.le_of_lt env.max_lim) state run lifted noAdvance
    exact epoch strict (fun epoch => (before epoch).1) active

#print axioms same_ack_walk

end AckFirst
end TcpLayerTopDataGeneralGoSameAckCong
