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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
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
  take_window_cong_with_epoch zwp_acked_cong_with_epoch after_ack_cong_with_epoch SackEntryCong) in
/-- The ACK check on an ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING or
LAST-ACK row whose segment acknowledges SND.UNA, split at `duplicate` and the SACK entry check: `self2` is the row after the
SACK and ECN-Echo steps (congestion only lowered, `round_end` kept or at
SND.MAX, the cold send fields `cong_sync` reads kept, SND.UNA, SND.MAX and the
window heard kept), `self3` is `duplicate`'s row on a segment it handles and
`self2` otherwise, `self4` is `self3` or its SACK entry into fast recovery,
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
    (issued : c.send.iss.val < c.send.una.val)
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
      ((seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val) →
        arrive.Conn.duplicate iR iM eR eM self2 seg.window ece newSack = ok self3) ∧
      (¬ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val) → self3 = self2) ∧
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
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hopen with state | state | state | state | state | state <;> rw [state] <;> exact nofun
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases hopen with state | state | state | state | state | state <;> rw [state] <;> exact nofun
  have inside : TcpEffect.AckInside c c.send.una := by
    cases (TcpEffect.arrive_ack_with_effect iR iM eR eM c seg sack sack_len _).mp hgo with
    | @accept ack _ _ lift inRange _ _ _ =>
      cases Result.ok_injective (hlift.symm.trans lift)
      exact inRange
  have wrapper := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len c.send.una hlift inside notSynReceived
  rw [wrapper.1 (fun ⟨_, lt⟩ => Nat.lt_irrefl _ lt)] at hgo
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨⟨st, timeWait⟩, stateRun, hgo⟩ := bind_ok_inv hgo
  have stateResult : (st, timeWait) = (c.incarnation.state, false) := by
    cases state : c.incarnation.state <;> rw [state] at stateRun <;>
      first | exact (notTimeWait state).elim | exact (ok_inj stateRun).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj stateResult
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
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
      ColdFrame c self1 := by
    split at h1
    · obtain ⟨⟨r0, b0⟩, hr0, h1⟩ := bind_ok_inv h1
      have hr0e : r0 = c.congestion.recovery := by
        cases hk : c.congestion.recovery <;> rw [hk] at hr0 <;> exact (Prod.mk.inj (ok_inj hr0)).1.symm
      subst hr0e
      simp only [uncurry_apply_pair] at h1
      obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
      obtain ⟨l1, sk, segs, mask, hrun, hboard, -, -, hsound⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
              incarnation.agreed := { c.agreed with sack := c.agreed.sack },
              incarnation.send := { c.send with max_window := mw },
              incarnation.congestion := { c.congestion with recovery := c.congestion.recovery },
              recovery_exit := none } : conn.Conn B E)
          sack sack_len _ c.send.una hsacked hlim
      rw [hrun] at hing
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsound, hboard,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      have hrow0 : ({ c with
          incarnation.agreed := { c.agreed with sack := c.agreed.sack },
          incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E) =
          { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } := rfl
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hsacked,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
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
  obtain ⟨-, -, -, -, -, -, -, -, s1set, s1pls, s1ple, s1cms, s1runs, s1cold⟩ := id hself1
  have eceEpoch :
      self2.cc.cubic.epoch_active = false ∨
        (self2.cc.cubic = c.cc.cubic ∧
          (c.settings.algorithm = .Cubic → self2.congestion.cwnd = c.congestion.cwnd)) := by
    have e1 : self1.cc = c.cc := hself1.2.2.2.2.2.1
    have cwnd : self1.congestion.cwnd = c.congestion.cwnd :=
      congrArg congestion.Congestion.cwnd hself1.1
    split at h2
    · have native := TcpLayerTopDataGeneralGoReactCong.handle_ece_epoch h2
      rwa [e1, cwnd, s1set] at native
    · obtain rfl := ok_inj h2
      exact Or.inr ⟨congrArg conn.Cc.cubic e1, fun _ => cwnd⟩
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
        s1cold.trans (ColdFrame.of_eq hround.2.1)⟩
    · obtain rfl := ok_inj h2
      exact ⟨by rw [hself1.1]; exact TcpLayerTopCloseArriveAckSpec.EceAckFrame.refl _, hself1.2.1,
        hself1.2.2.1, hself1.2.2.2.1, hself1.2.2.2.2.1,
        hself1.2.2.2.2.2.2.2.1, s1set, s1pls, s1ple, s1cms, s1runs, hwf1,
        Or.inl (congrArg congestion.Congestion.round_end hself1.1), s1cold⟩
  obtain ⟨hframe, hhas, hlast, huna, hmax, -, s2set, s2pls, s2ple, s2cms, s2runs,
    s2wf, s2round, s2cold⟩ := hself2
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
              incarnation.agreed := { c.agreed with sack := c.agreed.sack },
              incarnation.send := { c.send with max_window := mw },
              incarnation.congestion := { c.congestion with recovery := c.congestion.recovery },
              recovery_exit := none } : conn.Conn B E)
          sack sack_len _ c.send.una hsacked hlim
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
  -- the duplicate stage: SEG.ACK is SND.UNA, so no advance
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hnoadv : ((self2.send.una < c.send.una) && (c.send.una <= self2.send.max)) = false := by
    rw [huna]; simp
  rw [hnoadv] at h3
  simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerHas.has_eq,
    bind_ok] at h3
  have hmss2 : self2.congestion.mss.val ≤ 65535 := by rw [hframe.mss_kept]; exact hwf.1
  -- the duplicate stage's row against the row the ACK check started from
  have hstage : self3.congestion.mss.val ≤ 65535 ∧ self3.settings = c.settings := by
    split at h3
    · rename_i hd
      have hlt : self2.send.una.val < self2.send.max.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.2
      obtain ⟨cm, rs, cg', ka, ecn', sc, cb, hrun, hwf3, -⟩ :=
        TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec iR iM eR eM lwE self2 seg.window
          _ newSack s2cms s2runs (by rw [huna]; exact hfloor) hlt (by rw [hmax]; exact hceil) s2wf
      rw [hrun] at h3
      obtain rfl := ok_inj h3
      exact ⟨hwf3.1, s2set⟩
    · obtain rfl := ok_inj h3
      exact ⟨hmss2, s2set⟩
  -- the SACK entry check, then the rest of the ACK check, which keeps the congestion state
  -- and the scoreboard
  obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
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
    have keep (h : self4 = self3) :
        self4.state = self3.state ∧ self4.sacked = self3.sacked ∧
        ((∃ dups mask, self4 = { self3 with
            incarnation := { self3.incarnation with
              cold_mask := mask,
              send_cold := { self3.send_cold with sack_dups := dups } } }) ∨
          ((∃ r3, TcpEffect.EnterSackDupStep iR iM eR eM self3 newSack r3 ∧
              TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
                r3 r3.sacked self4.congestion) ∧
            (self4.cc.cubic.epoch_active = false ∨
              (self3.settings.algorithm = .Reno ∧ self4.cc.cubic = self3.cc.cubic)))) := by
      subst h; exact ⟨rfl, rfl, Or.inl ⟨self4.send_cold.sack_dups, self4.cold_mask, rfl⟩⟩
    split at h4
    · split at h4
      · split at h4
        · obtain ⟨row1, dupStep, ksacked, -, -, kstate, kout⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong_with_epoch hstage.1 h4
          rcases kout with kout | ⟨ksec, kep⟩
          · obtain ⟨dups0, mask0, hrow1⟩ := dupStep.exists_shape
            rw [kout, hrow1]
            exact ⟨rfl, rfl, Or.inl ⟨dups0, mask0, rfl⟩⟩
          · exact ⟨kstate, ksacked, Or.inr ⟨⟨row1, dupStep, ksec⟩, kep⟩⟩
        · exact keep (ok_inj h4).symm
      · exact keep (ok_inj h4).symm
    · exact keep (ok_inj h4).symm
  have hentryCong := hentry.2.2.imp_right And.left
  have hentryEpoch := hentry.2.2.imp_right And.right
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
  by_cases hd : (((((c.send.una = self2.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
      (self2.send.una > self2.send.iss)) = true
  · simp only [hd, ↓reduceIte] at h3
    refine ⟨self2, self3, self4, _, newSack, hframe, s2round, s2cold, huna, hmax, hkeep2, hhas,
      hlast, fun _ => h3, fun hA => ?_, hentryCong, hrest.2.2.1, hrest.1,
      finish (duplicate_epoch hmss2 h3)⟩
    exfalso; apply hA
    have hdv := hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdv
    refine ⟨hdv.1.1.1.2, ?_, ?_⟩
    · cases hx : ((seg.flags &&& arrive.FIN) != 0#u8)
      · rfl
      · simp [hx] at hd
    · have := hdv.1.2; rw [hmax, huna] at this; exact this
  · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte] at h3
    have h3e := ok_inj h3
    refine ⟨self2, self3, self4, false, newSack, hframe, s2round, s2cold, huna, hmax, hkeep2,
      hhas, hlast, fun hA => ?_, fun _ => h3e.symm, hentryCong, hrest.2.2.1, hrest.1,
      finish (by rw [← h3e]; exact Or.inr ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩)⟩
    exfalso; apply hd
    obtain ⟨ht, hf, hfl⟩ := hA
    simp only [Bool.and_eq_true, decide_eq_true_eq, hkeep2.1, huna, hmax, ht, hf]
    exact ⟨⟨⟨⟨trivial, trivial⟩, by simp⟩, hfl⟩, issued⟩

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
    (issued : c.send.iss.val < c.send.una.val)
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
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, epoch⟩ :=
      same_ack_walk lwE env.sacked limit env.cong env.cold floor
        (Nat.le_of_lt env.max_lim) state issued run lifted
    exact epoch before active
  · have strict : ack.val < c.send.una.val :=
      Nat.lt_of_le_of_ne noAdvance (fun eq => same (UScalar.eq_of_val_eq eq))
    obtain ⟨_, _, _, _, _, _, _, _, _, _, epoch, -⟩ :=
      TcpLayerTopDataGeneralGoReactCong.same_ack_congestion lwE env.sacked limit
        env.cong env.cold floor (Nat.le_of_lt env.max_lim) state run lifted noAdvance
    exact epoch strict (fun epoch => (before epoch).1) active

#print axioms same_ack_walk

end AckFirst
end TcpLayerTopDataGeneralGoSameAckCong
