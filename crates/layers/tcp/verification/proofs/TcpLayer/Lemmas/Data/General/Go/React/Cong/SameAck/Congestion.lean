import TcpLayer.Lemmas.Arrive.AcceptedAck
import TcpLayer.Lemmas.Arrive.DuplicateSendKept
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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceHoldSource
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Duplicate.DuplicateTotalCapSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.CongFloor.Ece
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Window
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.SackEcn.HandleEceRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has

import TcpLayer.Effect.Arrive.ArriveAckWith
/-! # TcpLayerTopDataGeneralGoReactCong: same_ack_congestion: the congestion state after the ACK check on the same-ACK slice -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactCong

section AckCongestion
open TcpLayerArrive (bind_ok_inv ok_inj)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopCloseArriveUnaSpec (DuplicateFirstGuard) in
/-- The congestion state the ACK check leaves on an ESTABLISHED, FIN-WAIT-1,
FIN-WAIT-2, CLOSE-WAIT, CLOSING or LAST-ACK row whose SEG.ACK (lifted to `a`) does not pass SND.UNA: the same
ACK or an old one. Only `a = SND.UNA` reaches the duplicate stage and the SACK
entry. The ECN-Echo step's state `cg` only lowers
(`EceAckFrame`). The duplicate stage leaves `c3`: for a segment that
`duplicate` counts (no text, no FIN, data in flight, the last window heard)
and that starts no fast retransmit (`DupFirstGuard` fails on `cg`), a quiet
duplicate step; for such a segment that does start it (`DupFirstGuard` holds), a
row in fast recovery (the last conjunct); for every other segment `cg` with cwnd
at most lowered. Then
the SACK check (RFC 6675 section 5) either keeps `c3`, or enters fast
recovery from the duplicate stage's row (`PreEntry`, `SackEntryCong`): a
loss reaction. Read from the translated `arrive_ack_with`. -/
theorem same_ack_congestion (lwE : PoolProofs.Lawful eR eM)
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
    (hle : a.val ≤ c.send.una.val) :
    ∃ cg c3 : congestion.Congestion,
      TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion cg ∧
      (cg.round_end = c.congestion.round_end ∨ cg.round_end = c.send.max) ∧
      (a = c.send.una → c.send.iss.val < c.send.una.val → (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window) →
        ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una → DupQuiet cg c3) ∧
      ((a = c.send.una → c.send.iss.val < c.send.una.val → ¬ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window)) →
        c3 = { cg with cwnd := c3.cwnd } ∧ c3.cwnd.val ≤ cg.cwnd.val) ∧
      ((c2.congestion = c3 ∧
          (¬ (a = c.send.una ∧ seg.text = 0#usize ∧
            ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
            c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
            c.last_rx_ack_window = seg.window ∧
            TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una) → ColdFrame c c2)) ∨
        ∃ r3 : conn.Conn B E, a = c.send.una ∧ PreEntry c r3 c3 c2.sacked ∧
          SackEntryCong (eR := eR) (eM := eM) r3 c2.sacked c2.congestion ∧
          ∃ (r3_pre d : conn.Conn B E) (ece adv ns : Bool),
            TcpEffect.EnterSackDupStep iR iM eR eM r3_pre ns r3 ∧
            arrive.Conn.enter_sack_recovery iR iM eR eM r3_pre ece adv ns = ok d ∧
            c2.congestion = d.congestion ∧ c2.send_cold = d.send_cold ∧
            c.agreed.sack = conn.Sack.On ∧
            r3_pre.send_cold.sack_dups.val ≤ c.send_cold.sack_dups.val ∧
            (ns = true → ∃ (mw : U64) (inspect : Bool) (c1 : conn.Conn B E),
              arrive.Conn.ingest_sack_blocks iR iM eR eM
                ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
                sack sack_len inspect a = ok (true, c1))) ∧
      (∃ mw : U64, (((¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off) ∧ c2.sacked = c.sacked) ∨
          (c.agreed.sack = conn.Sack.On ∧ ∃ (inspect learned : Bool) (c1 : conn.Conn B E),
            arrive.Conn.ingest_sack_blocks iR iM eR eM
              ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
              sack sack_len inspect a = ok (learned, c1) ∧ c2.sacked = c1.sacked))) ∧
      (c.congestion.recovery ≠ .Fast → c2.congestion.recovery = c.congestion.recovery →
        SackRoundRead c c2) ∧
      (a.val < c.send.una.val →
        (c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic) →
        c2.cc.cubic.epoch_active = true →
        c2.cc.cubic = c.cc.cubic ∧ c2.congestion.cwnd = c.congestion.cwnd ∧
        c2.congestion.recovery = c.congestion.recovery) ∧
      (a = c.send.una → c.send.iss.val < c.send.una.val → (seg.text = 0#usize ∧
          ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window) →
        TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una → c3.recovery = .Fast) ∧
      (a.val < c.send.una.val → SackRoundRead c c2) ∧
      (a = c.send.una → c2.congestion.recovery = c.congestion.recovery →
        (c.congestion.repair = .Sack → c.agreed.sack = .On) → SackRoundRead c c2) ∧
      (c.congestion.recovery = .Fast → c2.congestion.recovery = .Fast) ∧
      ((c.congestion.recovery = .Fast → c.agreed.ecn = .On → c.send.una.val < c.ecn.reduced_until.val) →
        c.congestion.mss.val ≤ c.congestion.ssthresh.val →
        (c.congestion.recovery ≠ .Fast → c.congestion.mss.val ≤ c.congestion.cwnd.val) →
        c2.congestion.mss.val ≤ c2.congestion.ssthresh.val ∧
        (c.congestion.mss.val ≤ c.congestion.cwnd.val → c2.congestion.mss.val ≤ c2.congestion.cwnd.val)) := by
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases hopen with h | h | h | h | h | h <;> rw [h] <;> nofun
  obtain ⟨offered, newSack, ece, self1, self2, self3, self4, last, sackStep, eceStep, stage, entryStep, tail,
      after⟩ := TcpLayerArrive.accept_ack_unadvanced
    (TcpEffect.accept_of_go_not_due iR iM eR eM hgo hlift (fun due => Nat.not_lt.mpr hle due.2)).1
    notTimeWait hle
  let mw := TcpEffect.acceptAckMaxWindow c offered
  -- the SACK step keeps the congestion state, the window heard, SND.UNA and SND.MAX
  have hself1 : self1.congestion = c.congestion ∧ self1.has_rx_ack_window = c.has_rx_ack_window ∧
      self1.last_rx_ack_window = c.last_rx_ack_window ∧ self1.send.una = c.send.una ∧
      self1.send.max = c.send.max ∧ self1.cc = c.cc ∧ self1.agreed.ecn = c.agreed.ecn ∧
      self1.state = c.state ∧ self1.settings = c.settings ∧
      self1.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      self1.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
      TcpLayerTopInv.ColdMaskSound self1 ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked (self1.send.una.val + 1) self1.send.max.val ∧
      ColdFrame c self1 ∧ SackRoundRead c self1 ∧ self1.send.iss = c.send.iss ∧ self1.ecn = c.ecn ∧
      (((¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off) ∧ self1.sacked = c.sacked) ∨
        (c.agreed.sack = conn.Sack.On ∧ ∃ (inspect learned : Bool) (c1 : conn.Conn B E),
          arrive.Conn.ingest_sack_blocks iR iM eR eM
            ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
            sack sack_len inspect a = ok (learned, c1) ∧ self1.sacked = c1.sacked)) := by
    have row := TcpLayerTopCloseArriveAckSpec.sack_step_row lwE sackStep hsacked hlim
    cases sackStep with
    | ingest _ on run =>
      have round := ingest_sack_blocks_round run
      obtain ⟨_, _, _, _, rfl, board, sound⟩ := row
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sound hcms, board,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, round.imp_right (⟨·, on⟩), rfl, rfl,
        Or.inr ⟨on, _, _, _, run, rfl⟩⟩
    | skip none =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcms, hsacked,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl, rfl, rfl,
        Or.inl ⟨none.imp_left (fun zero => by rw [zero]; exact Nat.lt_irrefl _), rfl⟩⟩
  have hwf1 : TcpLayerTopInv.CongestionWf self1.congestion self1.cc.cubic := by
    rw [hself1.1, hself1.2.2.2.2.2.1]; exact hwf
  obtain ⟨-, -, -, -, -, -, s1Ecn, -, s1set, s1pls, s1ple, s1cms, s1runs, s1cold, s1round, s1iss,
    s1EcnState, s1sack⟩ := id hself1
  have eceFloor
      (guard : c.congestion.recovery = .Fast → c.agreed.ecn = .On → c.send.una.val < c.ecn.reduced_until.val)
      (threshold : c.congestion.mss.val ≤ c.congestion.ssthresh.val)
      (normalWindow : c.congestion.recovery ≠ .Fast → c.congestion.mss.val ≤ c.congestion.cwnd.val) :
      self2.congestion.mss.val ≤ self2.congestion.ssthresh.val ∧
      (c.congestion.mss.val ≤ c.congestion.cwnd.val → self2.congestion.mss.val ≤ self2.congestion.cwnd.val) := by
    cases eceStep with
    | ece on _ h2 =>
      by_cases fast : c.congestion.recovery = .Fast
      · have before : self1.incarnation.send.una.val < self1.incarnation.ecn.reduced_until.val := by
          change self1.send.una.val < self1.ecn.reduced_until.val
          rw [hself1.2.2.2.1, s1EcnState]
          exact guard fast (s1Ecn.symm.trans on)
        have kept := (TcpLayerSackEcn.handle_ece_rfc iR iM eR eM _ _ h2).1 (Or.inl before)
        rw [kept, hself1.1]
        exact ⟨threshold, id⟩
      · have oldThreshold : self1.incarnation.congestion.mss.val ≤ self1.incarnation.congestion.ssthresh.val := by
          change self1.congestion.mss.val ≤ self1.congestion.ssthresh.val
          rw [hself1.1]; exact threshold
        have oldWindow : self1.incarnation.congestion.mss.val ≤ self1.incarnation.congestion.cwnd.val := by
          change self1.congestion.mss.val ≤ self1.congestion.cwnd.val
          rw [hself1.1]; exact normalWindow fast
        obtain ⟨mss, _, window, lower⟩ := TcpLayerTopCongFloor.handle_ece_floor iR iM eR eM h2 hwf1 oldWindow oldThreshold
        change self2.congestion.mss = self1.congestion.mss at mss
        rw [mss]
        exact ⟨lower, fun _ => window⟩
    | plain =>
      rw [hself1.1]
      exact ⟨threshold, id⟩
  have eceEpoch : self2.cc.cubic.epoch_active = false ∨
      (self2.cc.cubic = c.cc.cubic ∧
        (c.settings.algorithm = .Cubic → self2.congestion.cwnd = c.congestion.cwnd)) := by
    have cc : self1.cc = c.cc := hself1.2.2.2.2.2.1
    have cwnd : self1.congestion.cwnd = c.congestion.cwnd :=
      congrArg congestion.Congestion.cwnd hself1.1
    cases eceStep with
    | ece _ _ h2 =>
      have native := handle_ece_epoch h2
      rwa [cc, cwnd, s1set] at native
    | plain => exact Or.inr ⟨congrArg conn.Cc.cubic cc, fun _ => cwnd⟩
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
        self2.congestion.round_end = c.send.max) ∧ ColdFrame c self2 ∧ SackRoundRead c self2 ∧
      self2.send.iss = c.send.iss ∧ self2.sacked = self1.sacked := by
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
        s1cold.trans (ColdFrame.of_eq hround.2.1),
        s1round.keep (congrArg (·.ep_seg_sent) hround.2.1), s1iss, rfl⟩
    | plain =>
      exact ⟨by rw [hself1.1]; exact TcpLayerTopCloseArriveAckSpec.EceAckFrame.refl _, hself1.2.1,
        hself1.2.2.1, hself1.2.2.2.1, hself1.2.2.2.2.1,
        hself1.2.2.2.2.2.2.2.1, s1set, s1pls, s1ple, s1cms, s1runs, hwf1,
        Or.inl (congrArg congestion.Congestion.round_end hself1.1), s1cold, s1round, s1iss, rfl⟩
  obtain ⟨hframe, hhas, hlast, huna, hmax, -, s2set, s2pls, s2ple, s2cms, s2runs,
    s2wf, s2round, s2cold, s2count, hiss, s2sacked⟩ := hself2
  have hNewSack : self1.send_cold.sack_dups = c.send_cold.sack_dups ∧
      (newSack = true → c.agreed.sack = conn.Sack.On ∧
        ∃ (inspect : Bool) (c1 : conn.Conn B E),
          arrive.Conn.ingest_sack_blocks iR iM eR eM
            ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
            sack sack_len inspect a = ok (true, c1)) := by
    cases sackStep with
    | ingest _ on run =>
      have learned := run
      obtain ⟨_, _, _, -, refresh⟩ := TcpEffect.ingest_sack_blocks_shape run
      obtain ⟨_, masked⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
      cases ok_inj (masked.symm.trans refresh)
      exact ⟨rfl, fun hns => ⟨on, _, _, hns ▸ learned⟩⟩
    | skip => exact ⟨rfl, nofun⟩
  have hSackDups2 : self2.send_cold.sack_dups = c.send_cold.sack_dups := by
    cases eceStep with
    | ece _ _ h2 => rw [(handle_ece_round_cold hwf1.1 h2).2.1]; exact hNewSack.1
    | plain => exact hNewSack.1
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
  have hstage : self3.sacked = self2.sacked ∧ self3.congestion.mss.val ≤ 65535 ∧
      (self3.congestion.recovery = .None → PreEntry c self3 self3.congestion self3.sacked) ∧
      (¬ (a = c.send.una ∧ seg.text = 0#usize ∧
          ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window ∧
          TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion c.send.una) →
        ColdFrame c self3) ∧
      (c.congestion.recovery ≠ .Fast → self3.congestion.recovery ≠ .Fast →
        self3.send_cold.ep_seg_sent = self2.send_cold.ep_seg_sent) := by
    have pre2 : PreEntry c self2 self2.congestion self2.sacked :=
      ⟨huna, hmax, s2set, rfl, s2pls, s2ple, rfl, hkeep2.1, hkeep2.2.1, hkeep2.2.2⟩
    rcases stage with ⟨atUna, run⟩ | ⟨same, _⟩
    · have hlt : self2.send.una.val < self2.send.max.val := by rw [huna, hmax]; exact atUna.2.1
      obtain ⟨cm, rs, cg', ka, ecn', sc, cb, hrun, hwf3, -, -, -, -, -, -, -, -, -, -, -,
          hfirst, -, -, -⟩ :=
        TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec iR iM eR eM lwE self2 seg
          _ newSack s2cms s2runs (by rw [huna]; exact hfloor) hlt (by rw [hmax]; exact hceil) s2wf
      rw [hrun] at run
      obtain rfl := ok_inj run
      refine ⟨rfl, hwf3.1, ?_⟩
      by_cases counts : TcpEffect.CountsDuplicate self2 seg
      · by_cases hg : TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion self2.send.una
        · refine ⟨fun hnone => ?_, (fun hng => ?_), fun _ after => ?_⟩
          · have := (hfirst ⟨counts, hg⟩).2.2.2.2.1
            change cg'.recovery = _ at hnone
            rw [hnone] at this; cases this
          · exfalso; apply hng
            exact ⟨atUna.1, counts.no_text, bne_eq_false_iff_eq.mpr counts.no_fin, atUna.2.1,
              by rw [← hhas]; exact counts.heard, by rw [← hlast]; exact counts.same_window,
              by rw [← huna]; exact hg⟩
          · exact (after (hfirst ⟨counts, hg⟩).2.2.2.2.1).elim
        · obtain ⟨-, -, hfr, count, -, -⟩ := duplicate_counted_quiet hmss2 counts hg hrun
          refine ⟨fun _ => ?_, fun _ => s2cold.trans hfr.cold, ?_⟩
          · obtain ⟨-, -, -, f4, f5, -, -, -, -, f10, -⟩ := hfr
            exact ⟨huna, hmax, s2set, rfl, f4.trans s2pls, f5.trans s2ple, rfl, hkeep2.1,
              hkeep2.2.1, f10.trans hkeep2.2.2⟩
          · intro before _
            exact count (fun fast => before (hframe.recovery_kept.symm.trans fast))
      · have fr := duplicate_uncounted_frame counts hrun
        refine ⟨fun hnone => ?_, fun _ => s2cold.trans fr.2.2.2.2.1.cold, ?_⟩
        · have same := fr.1 (by
            intro hfast
            have h := congrArg congestion.Congestion.recovery fr.2.1
            change cg'.recovery = self2.incarnation.congestion.recovery at h
            change cg'.recovery = _ at hnone
            rw [hnone] at h
            change congestion.Recovery.None = self2.incarnation.congestion.recovery at h
            rw [hfast] at h; cases h)
          rw [same]; exact pre2
        · intro before _
          have kept := fr.1 (fun fast => before (hframe.recovery_kept.symm.trans fast))
          exact congrArg (fun row : conn.Conn B E => row.send_cold.ep_seg_sent) kept
    · obtain rfl := same.symm
      exact ⟨rfl, hmss2, fun _ => pre2, fun _ => s2cold, fun _ _ => rfl⟩
  -- in fast recovery the duplicate stage keeps fast recovery and ends the round only on time
  have hstageFast (hf : c.congestion.recovery = .Fast) :
      self3.congestion.recovery = .Fast ∧ RoundRepair self2 self3 :=
    dup_stage_fast hmss2 (hframe.recovery_kept.trans hf) stage
  -- the SACK entry check, then the rest of the ACK check, which keeps the congestion state
  -- and the scoreboard
  have hSackDups3 : self3.send_cold.sack_dups.val ≤ c.send_cold.sack_dups.val := by
    rw [← hSackDups2]
    rcases stage with ⟨_, run⟩ | ⟨same, _⟩
    · rcases (TcpLayerTopOpenGoRowRecords.duplicate_sack_dups run).1 with zero | kept
      · rw [zero]; exact Nat.zero_le _
      · rw [kept]
    · rw [same]
  have hentry : self4.state = self3.state ∧ self4.sacked = self3.sacked ∧
      ((self4.congestion = self3.congestion ∧ self4.cc = self3.cc ∧
          ColdFrame self3 self4 ∧ self4.send_cold.ep_seg_sent = self3.send_cold.ep_seg_sent) ∨
        (a = c.send.una ∧ c.agreed.sack = conn.Sack.On ∧ ∃ row1,
          TcpEffect.EnterSackDupStep iR iM eR eM self3 newSack row1 ∧
          SackEntryCong (eR := eR) (eM := eM) row1 row1.sacked self4.congestion ∧
          ∃ ece adv : Bool, arrive.Conn.enter_sack_recovery iR iM eR eM self3 ece adv newSack = ok self4)) := by
    rcases entryStep with rfl | ⟨haeq, hsackOn4, h4⟩
    · exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
    · obtain ⟨row1, dupStep, ksacked, -, -, kstate, kout⟩ := enter_sack_recovery_cong hstage.2.1 h4
      rcases kout with kout | kout
      · obtain ⟨_, _, hrow1⟩ := dupStep.exists_shape
        rw [kout, hrow1]
        exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
      · exact ⟨kstate, ksacked, Or.inr ⟨haeq, hsackOn4, row1, dupStep, kout, _, _, h4⟩⟩
  have hrest : c2.congestion = self4.congestion ∧ c2.sacked = self4.sacked ∧
      c2.send_cold = self4.send_cold ∧ c2.cc = self4.cc := by
    obtain ⟨congestion, sacked, cold, control⟩ := after_ack_cong_with_epoch after
    exact ⟨congestion.trans (congrArg (·.congestion) tail.1), sacked.trans (congrArg (·.sacked) tail.1),
      cold.trans (congrArg (·.send_cold) tail.1), control.trans (congrArg (·.cc) tail.1)⟩
  have oldRow (old : a.val < c.send.una.val) : self3 = self2 :=
    stage.row_of_not fun atUna => Nat.ne_of_lt old (congrArg UScalar.val atUna.1)
  have oldEpoch (old : a.val < c.send.una.val)
      (before : c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic)
      (active : c2.cc.cubic.epoch_active = true) :
      c2.cc.cubic = c.cc.cubic ∧ c2.congestion.cwnd = c.congestion.cwnd ∧
      c2.congestion.recovery = c.congestion.recovery := by
    have same3 := oldRow old
    have same4 : self4.congestion = self3.congestion ∧ self4.cc = self3.cc := by
      rcases hentry.2.2 with ⟨hc4, hcc4, _, _⟩ | ⟨equal, _⟩
      · exact ⟨hc4, hcc4⟩
      · rw [equal] at old
        exact (Nat.lt_irrefl _ old).elim
    have epoch : c2.cc = self2.cc := by rw [hrest.2.2.2, same4.2, same3]
    have cong : c2.congestion = self2.congestion := by rw [hrest.1, same4.1, same3]
    rw [epoch] at active
    rcases eceEpoch with stopped | ⟨cc, cwnd⟩
    · rw [stopped] at active
      cases active
    · have cubic := before (cc ▸ active)
      exact ⟨(congrArg conn.Cc.cubic epoch).trans cc,
        (congrArg congestion.Congestion.cwnd cong).trans (cwnd cubic),
        (congrArg congestion.Congestion.recovery cong).trans hframe.recovery_kept⟩
  have hC : (c2.congestion = self3.congestion ∧
        (¬ (a = c.send.una ∧ seg.text = 0#usize ∧
          ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window ∧
          TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion c.send.una) →
          ColdFrame c c2)) ∨
      ∃ r3 : conn.Conn B E, a = c.send.una ∧ PreEntry c r3 self3.congestion c2.sacked ∧
        SackEntryCong (eR := eR) (eM := eM) r3 c2.sacked c2.congestion ∧
        ∃ (r3_pre d : conn.Conn B E) (ece adv ns : Bool),
          TcpEffect.EnterSackDupStep iR iM eR eM r3_pre ns r3 ∧
          arrive.Conn.enter_sack_recovery iR iM eR eM r3_pre ece adv ns = ok d ∧
          c2.congestion = d.congestion ∧ c2.send_cold = d.send_cold ∧
          c.agreed.sack = conn.Sack.On ∧
          r3_pre.send_cold.sack_dups.val ≤ c.send_cold.sack_dups.val ∧
          (ns = true → ∃ (mw : U64) (inspect : Bool) (c1 : conn.Conn B E),
            arrive.Conn.ingest_sack_blocks iR iM eR eM
              ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
              sack sack_len inspect a = ok (true, c1)) := by
    rcases hentry.2.2 with ⟨hc4, _, hcf4, _⟩ | ⟨haeq, hsackOn4, row1, dupStep, entered, ece, adv, hrun⟩
    · left
      refine ⟨by rw [hrest.1, hc4], fun hng => ?_⟩
      exact ((hstage.2.2.2.1 hng).trans hcf4).trans (ColdFrame.of_eq hrest.2.2.1)
    · right
      obtain ⟨_, _, hrow1⟩ := dupStep.exists_shape
      have hrec1 : self3.congestion.recovery = .None := by
        have h1 := entered.1; rw [hrow1] at h1; exact h1
      have pre := hstage.2.2.1 hrec1
      refine ⟨row1, haeq, ?_, ?_, self3, self4, ece, adv, newSack, dupStep, hrun, hrest.1, hrest.2.2.1,
        hsackOn4, hSackDups3, fun hns => ⟨mw, (hNewSack.2 hns).2⟩⟩
      · rw [hrest.2.1, hentry.2.1, hrow1]; exact pre
      · rw [hrest.2.1, hentry.2.1, hrest.1]
        have hs1 : row1.sacked = self3.sacked := by rw [hrow1]
        rw [← hs1]; exact entered
  have quietRound (before : c.congestion.recovery ≠ .Fast)
      (recovery : c2.congestion.recovery = c.congestion.recovery) : SackRoundRead c c2 := by
    rcases hentry.2.2 with ⟨hc4, _, _, hep4⟩ | ⟨_, _, _, _, entered, -⟩
    · have after : self3.congestion.recovery ≠ .Fast := by
        rw [← hc4, ← hrest.1, recovery]
        exact before
      exact s2count.keep (((congrArg (·.ep_seg_sent) hrest.2.2.1).trans hep4).trans (hstage.2.2.2.2 before after))
    · have finish := entered.2.2.2.2.1
      rw [← hrest.1, recovery] at finish
      exact (before finish).elim
  -- an ACK below SND.UNA: no duplicate stage and no SACK entry, so the round's send count is
  -- what the SACK blocks left (`ep_round_check` in fast recovery)
  have oldRound (old : a.val < c.send.una.val) : SackRoundRead c c2 := by
    have same3 := oldRow old
    rcases hentry.2.2 with ⟨_, _, _, hep4⟩ | ⟨equal, _⟩
    · exact s2count.keep (((congrArg (·.ep_seg_sent) hrest.2.2.1).trans hep4).trans
        (congrArg (·.ep_seg_sent) (congrArg conn.Conn.send_cold same3)))
    · rw [equal] at old
      exact (Nat.lt_irrefl _ old).elim
  -- SEG.ACK = SND.UNA with the recovery state kept: outside fast recovery the round count is
  -- `quietRound`'s; in fast recovery the duplicate stage ends the round only on time, which
  -- reads SACK repair (`ep_round_check` with nothing covered)
  have sameRound (recovery : c2.congestion.recovery = c.congestion.recovery)
      (repairSack : c.congestion.repair = .Sack → c.agreed.sack = .On) : SackRoundRead c c2 := by
    by_cases before : c.congestion.recovery = .Fast
    · obtain ⟨fast3, rep⟩ := hstageFast before
      rcases hentry.2.2 with ⟨_, _, _, hep4⟩ | ⟨_, _, row1, dupStep, entered, -⟩
      · have ep : c2.send_cold.ep_seg_sent = self3.send_cold.ep_seg_sent :=
          (congrArg (·.ep_seg_sent) hrest.2.2.1).trans hep4
        rcases rep with kept | ⟨zero, sackRep⟩
        · exact s2count.keep (ep.trans kept)
        · unfold SackRoundRead
          exact Or.inr ⟨ep.trans zero,
            repairSack (by rw [← hframe.repair_kept]; exact sackRep)⟩
      · obtain ⟨_, _, hrow1⟩ := dupStep.exists_shape
        have h1 := entered.1; rw [hrow1] at h1
        have bad := h1.symm.trans fast3
        cases bad
    · exact quietRound before recovery
  have hSack : ∃ mw' : U64, (((¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off) ∧ c2.sacked = c.sacked) ∨
      (c.agreed.sack = conn.Sack.On ∧ ∃ (inspect learned : Bool) (c1 : conn.Conn B E),
        arrive.Conn.ingest_sack_blocks iR iM eR eM
          ({ c with incarnation.send := { c.send with max_window := mw' }, recovery_exit := none } : conn.Conn B E)
          sack sack_len inspect a = ok (learned, c1) ∧ c2.sacked = c1.sacked)) := by
    refine ⟨mw, ?_⟩
    rw [hrest.2.1, hentry.2.1, hstage.1, s2sacked]
    exact s1sack
  -- a duplicate-shaped segment that passes `DupFirstGuard` starts fast recovery
  have hfirst3 : a = c.send.una → c.send.iss.val < c.send.una.val → (seg.text = 0#usize ∧
        ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = seg.window) →
      TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion c.send.una →
      self3.congestion.recovery = .Fast := by
    intro ha issued hA hg
    obtain ⟨ht, hf, hfl, hh, hl⟩ := hA
    have run := stage.run_of_plain ⟨ha, hfl, issued⟩ ht (bne_eq_false_iff_eq.mp hf)
    have hlt : self2.send.una.val < self2.send.max.val := by rw [huna, hmax]; exact hfl
    obtain ⟨cm, rs, cg', ka, ecn', sc, cb, hrun, -, -, -, -, -, -, -, -, -, -, -, -,
        hfirst, -, -, -⟩ :=
      TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec iR iM eR eM lwE self2 seg
        _ newSack s2cms s2runs (by rw [huna]; exact hfloor) hlt (by rw [hmax]; exact hceil) s2wf
    rw [hrun] at run
    obtain rfl := ok_inj run
    exact (hfirst ⟨⟨ht, bne_eq_false_iff_eq.mp hf, hhas.trans hh, hlast.trans hl⟩,
      by rw [huna]; exact hg⟩).2.2.2.2.1
  have fastKept (fast : c.congestion.recovery = .Fast) : c2.congestion.recovery = .Fast := by
    rw [hrest.1]
    rcases hentry.2.2 with ⟨hc4, _, _, _⟩ | ⟨_, _, _, _, entered, _⟩
    · rw [hc4]; exact (hstageFast fast).1
    · exact entered.2.2.2.2.1
  have floors
      (guard : c.congestion.recovery = .Fast → c.agreed.ecn = .On → c.send.una.val < c.ecn.reduced_until.val)
      (threshold : c.congestion.mss.val ≤ c.congestion.ssthresh.val)
      (window : c.congestion.recovery ≠ .Fast → c.congestion.mss.val ≤ c.congestion.cwnd.val) :
      c2.congestion.mss.val ≤ c2.congestion.ssthresh.val ∧
      (c.congestion.mss.val ≤ c.congestion.cwnd.val → c2.congestion.mss.val ≤ c2.congestion.cwnd.val) := by
    obtain ⟨eceThreshold, eceWindow⟩ := eceFloor guard threshold window
    have dupFloors : self3.congestion.mss.val ≤ self3.congestion.ssthresh.val ∧
        (c.congestion.mss.val ≤ c.congestion.cwnd.val → self3.congestion.mss.val ≤ self3.congestion.cwnd.val) := by
      rcases stage with ⟨atUna, ran⟩ | ⟨same, _⟩
      · have flight : self2.send.una.val < self2.send.max.val := by rw [huna, hmax]; exact atUna.2.1
        obtain ⟨_, _, _, _, _, _, _, run, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, floor⟩ :=
          TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec iR iM eR eM lwE self2 seg
            _ newSack s2cms s2runs (by rw [huna]; exact hfloor) flight (by rw [hmax]; exact hceil) s2wf
        rw [run] at ran
        obtain rfl := ok_inj ran
        exact ⟨(floor eceThreshold).1, fun old => (floor eceThreshold).2 (eceWindow old)⟩
      · rw [same]
        exact ⟨eceThreshold, eceWindow⟩
    rw [hrest.1]
    rcases hentry.2.2 with ⟨hc4, _, _, _⟩ | ⟨_, _, _, _, _, _, _, entered⟩
    · rw [hc4]; exact dupFloors
    · obtain ⟨afterThreshold, afterWindow⟩ := enter_sack_recovery_floor hstage.2.1 entered dupFloors.1
      exact ⟨afterThreshold, fun old => afterWindow (dupFloors.2 old)⟩
  refine ⟨self2.congestion, self3.congestion, hframe, s2round, ?_⟩
  rcases stage with ⟨atUna, run⟩ | ⟨same, carries⟩
  · obtain ⟨hmis, hq⟩ := duplicate_quiet hmss2 run
    refine ⟨fun _ _ hA hg => ?_, fun hA => ?_, hC, hSack, quietRound, oldEpoch,
      hfirst3, oldRound, (fun _ => sameRound), fastKept, floors⟩
    · rw [← huna] at hg
      exact (hq ⟨hA.1, bne_eq_false_iff_eq.mp hA.2.1, hhas.trans hA.2.2.2.1, hlast.trans hA.2.2.2.2⟩ hg).1
    · refine (fun hmv => ⟨(hmis hmv).2.1, (hmis hmv).2.2.1.1⟩) fun counts => ?_
      exact hA atUna.1 atUna.2.2 ⟨counts.no_text, bne_eq_false_iff_eq.mpr counts.no_fin,
        atUna.2.1, hhas.symm.trans counts.heard, hlast.symm.trans counts.same_window⟩
  · obtain rfl := same.symm
    exact ⟨fun ha issued hA => absurd ⟨hA.1, bne_eq_false_iff_eq.mp hA.2.1⟩
        (carries ⟨ha, hA.2.2.1, issued⟩), fun _ => ⟨rfl, le_rfl⟩, hC, hSack, quietRound, oldEpoch,
      hfirst3, oldRound, (fun _ => sameRound), fastKept, floors⟩

end AckCongestion

#print axioms same_ack_congestion

end TcpLayerTopDataGeneralGoReactCong
