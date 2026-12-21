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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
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
`duplicate` handles (no text, no FIN, data in flight, the last window heard)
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
      (((seg.flags &&& arrive.FIN) != 0#u8) = true →
        c2.congestion.recovery = c.congestion.recovery → SackRoundRead c c2) ∧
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
  have openState : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
      c.incarnation.state = .FinWait2 ∨ c.incarnation.state = .CloseWait ∨
      c.incarnation.state = .Closing ∨ c.incarnation.state = .LastAck := hopen
  -- SEG.ACK does not pass SND.UNA
  have hna : ¬ (c.incarnation.send.una < a) := fun h =>
    absurd (show c.send.una.val < a.val from h) (Nat.not_lt.mpr hle)
  have hgo := (TcpEffect.accept_of_go_not_due iR iM eR eM hgo hlift (fun due => hna due.2)).1
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  -- the TIME-WAIT match: not TIME-WAIT
  obtain ⟨⟨state, timeWait⟩, stateRead, hgo⟩ := bind_ok_inv hgo
  have sameState : (state, timeWait) = (c.incarnation.state, false) := by
    rcases openState with read | read | read | read | read | read <;>
      rw [read] at stateRead ⊢ <;> exact (ok_inj stateRead).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj sameState
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  have sackFlag : b1 = true → c.agreed.sack = .On := by
    intro flag
    cases read : c.agreed.sack with
    | Off =>
      rw [read] at hs1
      have bit := (Prod.mk.inj (ok_inj hs1)).2
      rw [flag] at bit
      cases bit
    | On => rfl
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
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
    split at h1
    · rename_i taking
      obtain ⟨⟨r0, b0⟩, hr0, h1⟩ := bind_ok_inv h1
      have hr0e : r0 = c.congestion.recovery := by
        cases hk : c.congestion.recovery <;> rw [hk] at hr0 <;> exact (Prod.mk.inj (ok_inj hr0)).1.symm
      subst hr0e
      simp only [uncurry_apply_pair] at h1
      obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
      have hingKeep := hing
      obtain ⟨l1, sk, segs, mask, hrun, hboard, -, -, hsound⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
              incarnation.state := c.incarnation.state,
              incarnation.agreed := { c.agreed with sack := c.agreed.sack },
              incarnation.send := { c.send with max_window := mw },
              incarnation.congestion := { c.congestion with recovery := c.congestion.recovery },
              recovery_exit := none } : conn.Conn B E)
          sack sack_len _ a hsacked hlim
      have round := ingest_sack_blocks_round hing
      rw [hrun] at hing
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsound, hboard,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl, rfl, ?_⟩
      · rcases round with kept | reset
        · exact Or.inl kept
        · simp only [Bool.and_eq_true] at taking
          exact Or.inr ⟨reset, sackFlag taking.2⟩
      · have flag : c.agreed.sack = conn.Sack.On := by
          simp only [Bool.and_eq_true] at taking
          exact sackFlag taking.2
        exact Or.inr ⟨flag, _, _, _, hingKeep, rfl⟩
    · rename_i notTaking
      have why : ¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off := by
        cases read : c.agreed.sack with
        | Off => exact Or.inr rfl
        | On =>
          left
          intro pos
          apply notTaking
          rw [read] at hs1
          have bit := (Prod.mk.inj (ok_inj hs1)).2
          rw [← bit]
          simp [pos]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      have hrow0 : ({ c with
          incarnation.state := c.incarnation.state,
          incarnation.agreed := { c.agreed with sack := c.agreed.sack },
          incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E) =
          { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } := rfl
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hsacked,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl, rfl, rfl, Or.inl ⟨why, rfl⟩⟩
      rw [hrow0]; exact hcms
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hee : e = self1.agreed.ecn := by
    cases hk : self1.agreed.ecn <;> rw [hk] at he <;> exact (Prod.mk.inj (ok_inj he)).1.symm
  subst hee
  have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
      conn.Conn B E) = self1 := rfl
  obtain ⟨b3, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  rw [hs1eta] at h2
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
    split at h2
    · rename_i echo
      by_cases fast : c.congestion.recovery = .Fast
      · have on : c.agreed.ecn = .On := by
          cases enabled : c.agreed.ecn
          · rw [s1Ecn, enabled] at he
            have disabled : b2 = false := (Prod.mk.inj (ok_inj he)).2.symm
            simp [disabled] at echo
          · rfl
        have before : self1.incarnation.send.una.val < self1.incarnation.ecn.reduced_until.val := by
          change self1.send.una.val < self1.ecn.reduced_until.val
          rw [hself1.2.2.2.1, s1EcnState]
          exact guard fast on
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
    · rw [← ok_inj h2, hself1.1]
      exact ⟨threshold, id⟩
  have eceEpoch : self2.cc.cubic.epoch_active = false ∨
      (self2.cc.cubic = c.cc.cubic ∧
        (c.settings.algorithm = .Cubic → self2.congestion.cwnd = c.congestion.cwnd)) := by
    have cc : self1.cc = c.cc := hself1.2.2.2.2.2.1
    have cwnd : self1.congestion.cwnd = c.congestion.cwnd :=
      congrArg congestion.Congestion.cwnd hself1.1
    split at h2
    · have native := handle_ece_epoch h2
      rwa [cc, cwnd, s1set] at native
    · obtain rfl := ok_inj h2
      exact Or.inr ⟨congrArg conn.Cc.cubic cc, fun _ => cwnd⟩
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
    split at h2
    · have hround := handle_ece_round_cold hwf1.1 h2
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
    · obtain rfl := ok_inj h2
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
    split at h1
    · rename_i taking
      obtain ⟨⟨r0, b0⟩, hr0, h1⟩ := bind_ok_inv h1
      have hr0e : r0 = c.congestion.recovery := by
        cases hk : c.congestion.recovery <;> rw [hk] at hr0 <;> exact (Prod.mk.inj (ok_inj hr0)).1.symm
      subst hr0e
      simp only [uncurry_apply_pair] at h1
      obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
      have hingKeep := hing
      obtain ⟨l1, sk, segs, mask, hrun, -⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
              incarnation.state := c.incarnation.state,
              incarnation.agreed := { c.agreed with sack := c.agreed.sack },
              incarnation.send := { c.send with max_window := mw },
              incarnation.congestion := { c.congestion with recovery := c.congestion.recovery },
              recovery_exit := none } : conn.Conn B E)
          sack sack_len _ a hsacked hlim
      rw [hrun] at hing
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      refine ⟨rfl, fun hns => ?_⟩
      rw [hns] at hingKeep
      simp only [Bool.and_eq_true] at taking
      exact ⟨sackFlag taking.2, _, _, hingKeep⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, fun h => by cases h⟩
  have hSackDups2 : self2.send_cold.sack_dups = c.send_cold.sack_dups := by
    split at h2
    · rw [(handle_ece_round_cold hwf1.1 h2).2.1]; exact hNewSack.1
    · rw [← ok_inj h2]; exact hNewSack.1
  have hkeep1 : self1.send.iss = c.send.iss ∧ self1.send.fin = c.send.fin ∧
      self1.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment := by
    split at h1
    · obtain ⟨⟨r0, b0⟩, hr0, h1⟩ := bind_ok_inv h1
      have hr0e : r0 = c.congestion.recovery := by
        cases hk : c.congestion.recovery <;> rw [hk] at hr0 <;> exact (Prod.mk.inj (ok_inj hr0)).1.symm
      subst hr0e
      simp only [uncurry_apply_pair] at h1
      obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
      obtain ⟨l1, sk, segs, mask, hrun, -⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
              incarnation.state := c.incarnation.state,
              incarnation.agreed := { c.agreed with sack := c.agreed.sack },
              incarnation.send := { c.send with max_window := mw },
              incarnation.congestion := { c.congestion with recovery := c.congestion.recovery },
              recovery_exit := none } : conn.Conn B E)
          sack sack_len _ a hsacked hlim
      rw [hrun] at hing
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl⟩
  have hkeep2 : self2.send.iss = c.send.iss ∧ self2.send.fin = c.send.fin ∧
      self2.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment := by
    split at h2
    · have hf := TcpLayerArrive.handle_ece_frame iR iM eR eM _ _ h2
      have hc := (handle_ece_round_cold hwf1.1 h2).2.1
      have hs : self2.send = self1.send := hf.2.2
      exact ⟨by rw [hs]; exact hkeep1.1, by rw [hs]; exact hkeep1.2.1,
        by rw [hc]; exact hkeep1.2.2⟩
    · obtain rfl := ok_inj h2
      exact hkeep1
  -- the duplicate stage: SEG.ACK does not pass SND.UNA, so no advance
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hnoadv : ((self2.send.una < a) && (a <= self2.send.max)) = false := by
    have hna' : ¬ (c.send.una < a) := hna
    rw [huna]; simp [hna']
  rw [hnoadv] at h3
  simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerHas.has_eq,
    bind_ok] at h3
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
    split at h3
    · rename_i hd
      have hlt : self2.send.una.val < self2.send.max.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.2
      obtain ⟨cm, rs, cg', ka, ecn', sc, cb, hrun, hwf3, -, -, -, -, -, -, -, -, -, -, -,
          hfirst, -, -, -⟩ :=
        TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec iR iM eR eM lwE self2 seg.window
          _ newSack s2cms s2runs (by rw [huna]; exact hfloor) hlt (by rw [hmax]; exact hceil) s2wf
      rw [hrun] at h3
      obtain rfl := ok_inj h3
      have hdv := hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdv
      have htext : seg.text = 0#usize := hdv.1.1.1.2
      have hfinb : ((seg.flags &&& arrive.FIN) != 0#u8) = false := by
        cases hx : ((seg.flags &&& arrive.FIN) != 0#u8)
        · rfl
        · simp [hx] at hd
      have hlt' : c.send.una.val < c.send.max.val := by rw [← huna, ← hmax]; exact hlt
      refine ⟨rfl, hwf3.1, ?_⟩
      by_cases hw : self2.has_rx_ack_window = true ∧ self2.last_rx_ack_window = seg.window
      · by_cases hg : TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion self2.send.una
        · refine ⟨fun hnone => ?_, (fun hng => ?_), fun _ after => ?_⟩
          · have := (hfirst ⟨hw.1, hw.2, hg⟩).2.2.2.2.1
            change cg'.recovery = _ at hnone
            rw [hnone] at this; cases this
          · exfalso; apply hng
            exact ⟨hdv.1.1.1.1.trans huna, htext, hfinb, hlt',
              by rw [← hhas]; exact hw.1, by rw [← hlast]; exact hw.2,
              by rw [← huna]; exact hg⟩
          · exact (after (hfirst ⟨hw.1, hw.2, hg⟩).2.2.2.2.1).elim
        · obtain ⟨-, -, hfr, count, -, -⟩ := duplicate_quiet_same_window hmss2 hw.1 hw.2 hg hrun
          refine ⟨fun _ => ?_, fun _ => s2cold.trans hfr.cold, ?_⟩
          · obtain ⟨-, -, -, f4, f5, -, -, -, -, f10, -⟩ := hfr
            exact ⟨huna, hmax, s2set, rfl, f4.trans s2pls, f5.trans s2ple, rfl, hkeep2.1,
              hkeep2.2.1, f10.trans hkeep2.2.2⟩
          · intro before _
            exact count (fun fast => before (hframe.recovery_kept.symm.trans fast))
      · have moved : self2.has_rx_ack_window = false ∨ self2.last_rx_ack_window ≠ seg.window := by
          cases hh : self2.has_rx_ack_window
          · exact Or.inl rfl
          · exact Or.inr (fun hl => hw ⟨hh, hl⟩)
        have fr := duplicate_window_changed_frame moved hrun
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
    · obtain rfl := ok_inj h3
      exact ⟨rfl, hmss2, fun _ => pre2, fun _ => s2cold, fun _ _ => rfl⟩
  -- in fast recovery the duplicate stage keeps fast recovery and ends the round only on time
  have hstageFast (hf : c.congestion.recovery = .Fast) :
      self3.congestion.recovery = .Fast ∧ RoundRepair self2 self3 :=
    dup_stage_fast hmss2 (hframe.recovery_kept.trans hf) h3
  -- the SACK entry check, then the rest of the ACK check, which keeps the congestion state
  -- and the scoreboard
  obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
  have hSackDups3 (hnone3 : self3.congestion.recovery = .None) :
      self3.send_cold.sack_dups.val ≤ c.send_cold.sack_dups.val := by
    rw [← hSackDups2]
    have hsr : ∀ {x y : conn.Conn B E}, arrive.Conn.sack_recovery iR iM eR eM x = ok y →
        y.send_cold.sack_dups = x.send_cold.sack_dups := by
      intro x y h
      unfold arrive.Conn.sack_recovery at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      split at h
      · rw [← ok_inj h]
      · split at h
        · rw [← ok_inj h]
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · rw [← ok_inj h]
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry_apply_pair] at h
            split at h
            · rw [← ok_inj h]
            · obtain ⟨_, _, h⟩ := bind_ok_inv h
              rw [← ok_inj h]
    split at h3
    · have hrec2 : self2.congestion.recovery ≠ .Fast := by
        intro hf
        have hfast3 := (duplicate_fast_round hmss2 hf h3).1
        rw [hnone3] at hfast3; cases hfast3
      unfold arrive.Conn.duplicate at h3
      obtain ⟨⟨r0, f0⟩, hr0, h3⟩ := bind_ok_inv h3
      have hf0 : r0 = self2.incarnation.congestion.recovery ∧ f0 = false := by
        cases hk : self2.incarnation.congestion.recovery with
        | None => rw [hk] at hr0; exact ⟨(Prod.mk.inj (ok_inj hr0)).1.symm, (Prod.mk.inj (ok_inj hr0)).2.symm⟩
        | Fast => exact (hrec2 hk).elim
        | Timeout => rw [hk] at hr0; exact ⟨(Prod.mk.inj (ok_inj hr0)).1.symm, (Prod.mk.inj (ok_inj hr0)).2.symm⟩
      obtain ⟨hr0e, rfl⟩ := hf0
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, bind_ok] at h3
      subst hr0e
      split at h3
      · obtain ⟨⟨rep, b⟩, hrep, h3⟩ := bind_ok_inv h3
        simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h3
        rw [← ok_inj h3]
      · obtain ⟨_, _, h3⟩ := bind_ok_inv h3
        obtain ⟨⟨_, _⟩, _, h3⟩ := bind_ok_inv h3
        simp only [uncurry_apply_pair] at h3
        obtain ⟨⟨sc, _⟩, hsc, h3⟩ := bind_ok_inv h3
        have hscDups : sc.sack_dups = self2.send_cold.sack_dups := by
          split at hsc
          · obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
            exact congrArg (·.sack_dups) (Prod.mk.inj (ok_inj hsc)).1.symm
          · exact congrArg (·.sack_dups) (Prod.mk.inj (ok_inj hsc)).1.symm
        simp only [uncurry_apply_pair] at h3
        obtain ⟨⟨_, _, res⟩, _, h3⟩ := bind_ok_inv h3
        simp only [uncurry_apply_pair] at h3
        obtain ⟨_, _, h3⟩ := bind_ok_inv h3
        obtain ⟨s2, hs2, h3⟩ := bind_ok_inv h3
        have hs2Dups : s2.send_cold.sack_dups = self2.send_cold.sack_dups := by
          split at hs2
          · rewrite [conn.Conn.end_limited_credit_eq] at hs2
            rw [← ok_inj hs2]; exact hscDups
          · obtain ⟨⟨_, _⟩, _, hs2⟩ := bind_ok_inv hs2
            obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
            obtain ⟨⟨_, _⟩, _, hs2⟩ := bind_ok_inv hs2
            simp only [uncurry_apply_pair] at hs2
            rw [← ok_inj hs2]; exact hscDups
        obtain ⟨rf, _, h3⟩ := bind_ok_inv h3
        obtain ⟨s3, hs3, h3⟩ := bind_ok_inv h3
        have hs3Dups : s3.send_cold.sack_dups.val ≤ self2.send_cold.sack_dups.val := by
          split at hs3
          · obtain ⟨s4, _, hs3⟩ := bind_ok_inv hs3
            obtain ⟨s5, hs5, hs3⟩ := bind_ok_inv hs3
            have hs5Dups : s5.send_cold.sack_dups = 0#u8 := by
              split at hs5
              · rw [← ok_inj hs5]
              · obtain ⟨_, hbd, _⟩ := TcpLayerTopCloseArriveCcSpec.init_recovery_budget_value_spec iR iM eR eM _ _ _ _
                rw [hbd] at hs5; rw [← ok_inj hs5]
            obtain ⟨s6, hs6, hs3⟩ := bind_ok_inv hs3
            have hs6Dups : s6.send_cold.sack_dups = 0#u8 := by
              split at hs6
              · rw [← ok_inj hs6]; exact hs5Dups
              · unfold arrive.Conn.cap_successive_loss at hs6
                split at hs6
                · rw [← ok_inj hs6]; exact hs5Dups
                · iterate 6 (obtain ⟨_, _, hs6⟩ := bind_ok_inv hs6)
                  rw [← ok_inj hs6]; exact hs5Dups
            obtain ⟨s7, hs7, hs3⟩ := bind_ok_inv hs3
            have hs7Dups : s7.send_cold.sack_dups = 0#u8 := by
              split at hs7
              · obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
                obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
                obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
                rw [← ok_inj hs7]; exact hs6Dups
              · rw [← ok_inj hs7]; exact hs6Dups
            obtain ⟨⟨_, _⟩, _, hs3⟩ := bind_ok_inv hs3
            simp only [uncurry_apply_pair] at hs3
            obtain ⟨⟨_, _⟩, _, hs3⟩ := bind_ok_inv hs3
            simp only [uncurry_apply_pair] at hs3
            obtain ⟨_, hmask, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM _
            rw [hmask] at hs3
            rw [← ok_inj hs3]
            show s7.send_cold.sack_dups.val ≤ _
            rw [hs7Dups]; exact Nat.zero_le _
          · rw [← ok_inj hs3]
            exact Nat.le_of_eq (congrArg UScalar.val hs2Dups)
        obtain ⟨⟨r1, b1⟩, _, h3⟩ := bind_ok_inv h3
        obtain ⟨⟨r2, b2⟩, _, h3⟩ := bind_ok_inv h3
        simp only [uncurry_apply_pair] at h3
        split at h3
        · rw [hsr h3]; exact hs3Dups
        · rw [← ok_inj h3]; exact hs3Dups
    · rw [← ok_inj h3]
  have hentry : self4.state = self3.state ∧ self4.sacked = self3.sacked ∧
      ((self4.congestion = self3.congestion ∧ self4.cc = self3.cc ∧
          ColdFrame self3 self4 ∧ self4.send_cold.ep_seg_sent = self3.send_cold.ep_seg_sent) ∨
        (a = c.send.una ∧ c.agreed.sack = conn.Sack.On ∧ ∃ row1,
          TcpEffect.EnterSackDupStep iR iM eR eM self3 newSack row1 ∧
          SackEntryCong (eR := eR) (eM := eM) row1 row1.sacked self4.congestion ∧
          ∃ ece adv : Bool, arrive.Conn.enter_sack_recovery iR iM eR eM self3 ece adv newSack = ok self4)) := by
    have keep (h : self4 = self3) : self4.state = self3.state ∧ self4.sacked = self3.sacked ∧
        ((self4.congestion = self3.congestion ∧ self4.cc = self3.cc ∧
            ColdFrame self3 self4 ∧ self4.send_cold.ep_seg_sent = self3.send_cold.ep_seg_sent) ∨
          (a = c.send.una ∧ c.agreed.sack = conn.Sack.On ∧ ∃ row1,
            TcpEffect.EnterSackDupStep iR iM eR eM self3 newSack row1 ∧
            SackEntryCong (eR := eR) (eM := eM) row1 row1.sacked self4.congestion ∧
            ∃ ece adv : Bool, arrive.Conn.enter_sack_recovery iR iM eR eM self3 ece adv newSack = ok self4)) := by
      subst h; exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
    split at h4
    · rename_i hsack4
      have hsackOn4 : c.agreed.sack = conn.Sack.On := by
        simp only [Bool.and_eq_true] at hsack4
        exact sackFlag hsack4.2
      split at h4
      · rename_i hge
        have haeq : a = c.send.una := by
          have h1 : self2.send.una.val ≤ a.val := hge
          have h2 : self2.send.una.val = c.send.una.val := congrArg UScalar.val huna
          exact UScalar.eq_of_val_eq (by omega)
        split at h4
        · obtain ⟨row1, dupStep, ksacked, -, -, kstate, kout⟩ := enter_sack_recovery_cong hstage.2.1 h4
          rcases kout with kout | kout
          · obtain ⟨_, _, hrow1⟩ := dupStep.exists_shape
            rw [kout, hrow1]
            exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
          · exact ⟨kstate, ksacked, Or.inr ⟨haeq, hsackOn4, row1, dupStep, kout, _, _, h4⟩⟩
        · exact keep (ok_inj h4).symm
      · exact keep (ok_inj h4).symm
    · exact keep (ok_inj h4).symm
  have hrest : c2.congestion = self4.congestion ∧ c2.sacked = self4.sacked ∧
      c2.send_cold = self4.send_cold ∧ c2.cc = self4.cc := by
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : self5.congestion = self4.congestion ∧ self5.sacked = self4.sacked ∧
        self5.send_cold = self4.send_cold ∧ self5.cc = self4.cc := by
      split at h5
      · obtain ⟨_, _, h5⟩ := bind_ok_inv h5
        have := take_window_cong_with_epoch h5
        exact this
      · rw [← ok_inj h5]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : self6.congestion = self5.congestion ∧ self6.sacked = self5.sacked ∧
        self6.send_cold = self5.send_cold ∧ self6.cc = self5.cc := by
      split at h6
      · exact zwp_acked_cong_with_epoch h6
      · rw [← ok_inj h6]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self7, h7, hgo⟩ := bind_ok_inv hgo
    have e7 : self7.congestion = self6.congestion ∧ self7.sacked = self6.sacked ∧
        self7.send_cold = self6.send_cold ∧ self7.cc = self6.cc := by
      split at h7
      · obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self6
        rw [hrun] at h7
        rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨a1, a2, a3, a4⟩ := after_ack_cong_with_epoch hgo
    exact ⟨a1.trans (e7.1.trans (e6.1.trans e5.1)), a2.trans (e7.2.1.trans (e6.2.1.trans e5.2.1)),
      a3.trans (e7.2.2.1.trans (e6.2.2.1.trans e5.2.2.1)),
      a4.trans (e7.2.2.2.trans (e6.2.2.2.trans e5.2.2.2))⟩
  have oldEpoch (old : a.val < c.send.una.val)
      (before : c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic)
      (active : c2.cc.cubic.epoch_active = true) :
      c2.cc.cubic = c.cc.cubic ∧ c2.congestion.cwnd = c.congestion.cwnd ∧
      c2.congestion.recovery = c.congestion.recovery := by
    have neq : a ≠ self2.send.una := by
      rw [huna]
      intro equal
      rw [equal] at old
      exact Nat.lt_irrefl _ old
    have noDup : (((((a = self2.send.una) && (seg.text = 0#usize)) &&
        (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
        (self2.send.una > self2.send.iss)) = false := by simp [neq]
    have h3' := h3
    simp only [noDup, Bool.false_eq_true, ↓reduceIte] at h3'
    have same3 : self3 = self2 := (ok_inj h3').symm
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
        hsackOn4, hSackDups3 hrec1, fun hns => ⟨mw, (hNewSack.2 hns).2⟩⟩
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
  have finRound (fin : ((seg.flags &&& arrive.FIN) != 0#u8) = true)
      (recovery : c2.congestion.recovery = c.congestion.recovery) : SackRoundRead c c2 := by
    have noDup : (((((a = self2.send.una) && (seg.text = 0#usize)) &&
        (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
        (self2.send.una > self2.send.iss)) = false := by
      simp [fin]
    simp only [noDup, Bool.false_eq_true, ↓reduceIte] at h3
    have beforeEntry : self3 = self2 := (ok_inj h3).symm
    rcases hentry.2.2 with ⟨_, _, _, hep4⟩ | ⟨-, -, row1, dupStep, entered, -⟩
    · exact s2count.keep (((congrArg (·.ep_seg_sent) hrest.2.2.1).trans hep4).trans
        (congrArg (·.ep_seg_sent) (congrArg conn.Conn.send_cold beforeEntry)))
    · obtain ⟨_, _, hrow1⟩ := dupStep.exists_shape
      have start := entered.1
      rw [hrow1, beforeEntry, hframe.recovery_kept] at start
      have finish := entered.2.2.2.2.1
      rw [← hrest.1, recovery, start] at finish
      cases finish
  -- an ACK below SND.UNA: no duplicate stage and no SACK entry, so the round's send count is
  -- what the SACK blocks left (`ep_round_check` in fast recovery)
  have oldRound (old : a.val < c.send.una.val) : SackRoundRead c c2 := by
    have neq : a ≠ self2.send.una := by
      rw [huna]
      intro equal
      rw [equal] at old
      exact Nat.lt_irrefl _ old
    have noDup : (((((a = self2.send.una) && (seg.text = 0#usize)) &&
        (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
        (self2.send.una > self2.send.iss)) = false := by simp [neq]
    have h3' := h3
    simp only [noDup, Bool.false_eq_true, ↓reduceIte] at h3'
    have same3 : self3 = self2 := (ok_inj h3').symm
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
    have hd : (((((a = self2.send.una) && (seg.text = 0#usize)) &&
        (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
        (self2.send.una > self2.send.iss)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, huna, hmax, hiss, ht, hf, ha]
      exact ⟨⟨⟨⟨trivial, trivial⟩, by simp⟩, hfl⟩, issued⟩
    have h3' := h3
    simp only [hd, ↓reduceIte] at h3'
    have hlt : self2.send.una.val < self2.send.max.val := by rw [huna, hmax]; exact hfl
    obtain ⟨cm, rs, cg', ka, ecn', sc, cb, hrun, -, -, -, -, -, -, -, -, -, -, -, -,
        hfirst, -, -, -⟩ :=
      TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec iR iM eR eM lwE self2 seg.window
        _ newSack s2cms s2runs (by rw [huna]; exact hfloor) hlt (by rw [hmax]; exact hceil) s2wf
    rw [hrun] at h3'
    obtain rfl := ok_inj h3'
    exact (hfirst ⟨hhas.trans hh, hlast.trans hl,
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
      split at h3
      · rename_i duplicate
        have flight : self2.send.una.val < self2.send.max.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at duplicate
          exact duplicate.1.2
        obtain ⟨_, _, _, _, _, _, _, run, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, floor⟩ :=
          TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec iR iM eR eM lwE self2 seg.window
            _ newSack s2cms s2runs (by rw [huna]; exact hfloor) flight (by rw [hmax]; exact hceil) s2wf
        rw [run] at h3
        obtain rfl := ok_inj h3
        exact ⟨(floor eceThreshold).1, fun old => (floor eceThreshold).2 (eceWindow old)⟩
      · rw [← ok_inj h3]
        exact ⟨eceThreshold, eceWindow⟩
    rw [hrest.1]
    rcases hentry.2.2 with ⟨hc4, _, _, _⟩ | ⟨_, _, _, _, _, _, _, entered⟩
    · rw [hc4]; exact dupFloors
    · obtain ⟨afterThreshold, afterWindow⟩ := enter_sack_recovery_floor hstage.2.1 entered dupFloors.1
      exact ⟨afterThreshold, fun old => afterWindow (dupFloors.2 old)⟩
  refine ⟨self2.congestion, self3.congestion, hframe, s2round, ?_⟩
  by_cases hd : (((((a = self2.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
      (self2.send.una > self2.send.iss)) = true
  · simp only [hd, ↓reduceIte] at h3
    obtain ⟨hmis, hq⟩ := duplicate_quiet hmss2 h3
    refine ⟨fun _ _ hA hg => ?_, fun hA => ?_, hC, hSack, finRound, quietRound, oldEpoch,
      hfirst3, oldRound, (fun _ => sameRound), fastKept, floors⟩
    · rw [← huna] at hg
      exact (hq (by rw [hhas]; exact hA.2.2.2.1) (by rw [hlast]; exact hA.2.2.2.2) hg).1
    · have hdv := hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdv
      refine (fun hmv => ⟨(hmis hmv).2.1, (hmis hmv).2.2.1.1⟩) ?_
      by_contra hboth
      have issued : c.send.iss.val < c.send.una.val := by
        have issued := hdv.2
        rw [hiss, huna] at issued
        exact issued
      apply hA (hdv.1.1.1.1.trans huna) issued
      simp only [not_or, Bool.not_eq_false, ne_eq, Decidable.not_not] at hboth
      refine ⟨hdv.1.1.1.2, ?_, ?_, ?_, ?_⟩
      · cases hx : ((seg.flags &&& arrive.FIN) != 0#u8)
        · rfl
        · simp [hx] at hd
      · have := hdv.1.2; rw [hmax, huna] at this; exact this
      · rw [← hhas]; exact hboth.1
      · rw [← hlast]; exact hboth.2
  · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte] at h3
    have e3 := ok_inj h3
    subst e3
    refine ⟨fun ha issued hA => ?_, fun _ => ⟨rfl, le_rfl⟩, hC, hSack, finRound, quietRound, oldEpoch,
      hfirst3, oldRound, (fun _ => sameRound), fastKept, floors⟩
    exfalso; apply hd
    obtain ⟨ht, hf, hfl, -, -⟩ := hA
    simp only [Bool.and_eq_true, decide_eq_true_eq, huna, hmax, hiss, ht, hf, ha]
    exact ⟨⟨⟨⟨trivial, trivial⟩, by simp⟩, hfl⟩, issued⟩

end AckCongestion

#print axioms same_ack_congestion

end TcpLayerTopDataGeneralGoReactCong
