import FictionetLayerTcp
import TcpLayer.Effect.Arrive.EnterSackRecovery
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
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceHoldSource
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.EndLimitedCredit
import TcpLayer.Effect.Arrive.UpdateWindowScaled
import TcpLayer.Effect.Arrive.DuplicateSteps
import TcpLayer.Lemmas.Close.Arrive.CcSpec.DuplicateCases

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckFields
open TcpLayerArrive (ok_inj bind_ok_inv)

section Walk

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # TcpLayerTopDataGeneralGoSameAckFields: the ACK check's ECN state and retransmission timer (EcnKeep through the same-ACK walk) -/

/-! ## The ACK check's ECN state and retransmission timer -/

/-- A step that keeps the ECN state, the retransmission timer and the agreement. -/
def EcnKeep (x d : conn.Conn B E) : Prop :=
  d.ecn = x.ecn ∧ d.timers.retransmit = x.timers.retransmit ∧ d.agreed = x.agreed

theorem EcnKeep.trans {x y z : conn.Conn B E} (h1 : EcnKeep x y) (h2 : EcnKeep y z) :
    EcnKeep x z :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem EcnKeep.refl (x : conn.Conn B E) : EcnKeep x x := ⟨rfl, rfl, rfl⟩

/-- The SACK entry into fast recovery (RFC 6675 section 5) as a window
reduction under ECN (RFC 3168 section 6.1.2): the retransmission timer and the
agreement are kept, the ECN state takes the entry's marker
(`TcpLayerArrive.sackEntryEcn`: with ECN on, CWR owed and `reduced_until` at
SND.MAX), and the row moves from no recovery to fast recovery. -/
def EcnEntry (x d : conn.Conn B E) : Prop :=
  d.ecn = TcpLayerArrive.sackEntryEcn x.agreed.ecn x.ecn x.send.max ∧
  d.timers.retransmit = x.timers.retransmit ∧ d.agreed = x.agreed ∧
  x.congestion.recovery = .None ∧ d.congestion.recovery = .Fast

theorem EcnEntry.keep {x y z : conn.Conn B E} (h1 : EcnEntry x y) (h2 : EcnKeep y z)
    (hr : z.congestion.recovery = y.congestion.recovery) : EcnEntry x z :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2.1, h1.2.2.2.1, hr.trans h1.2.2.2.2⟩

theorem refresh_cold_mask_congestion {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    d.incarnation.congestion = x.incarnation.congestion := by
  obtain ⟨mask, hm, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM x
  rw [hm] at h
  rw [← ok_inj h]

theorem refresh_cold_mask_ecn {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : EcnKeep x d := by
  obtain ⟨mask, hm, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM x
  rw [hm] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem sack_recovery_ecn {x d : conn.Conn B E}
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) : EcnKeep x d := by
  unfold arrive.Conn.sack_recovery at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨cg, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        split at h
        · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem init_recovery_budget_ecn {x d : conn.Conn B E} {fl una nx : U64}
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x fl una nx = ok d) :
    EcnKeep x d ∧ d.send.max = x.send.max := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨f, fin_len⟩, -, h⟩ := bind_ok_inv h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]
  exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

theorem init_recovery_budget_congestion {x d : conn.Conn B E} {fl una nx : U64}
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x fl una nx = ok d) :
    d.incarnation.congestion = x.incarnation.congestion := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨f, fin_len⟩, -, h⟩ := bind_ok_inv h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]

theorem update_window_scaled_ecn {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) : EcnKeep x d := by
  rw [TcpEffect.update_window_scaled_eq] at h
  unfold TcpEffect.updateWindowScaled at h
  split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩)

theorem zwp_acked_ecn {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) : EcnKeep x d := by
  obtain ⟨_, hrun, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM x
  rw [hrun] at h
  rw [← ok_inj h, fields]; exact ⟨rfl, rfl, rfl⟩

theorem take_window_ecn {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) : EcnKeep x d := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_ecn hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨b1, b2, b3⟩ := zwp_acked_ecn h
      exact ⟨b1.trans a1.1, b2.trans a1.2.1, b3.trans a1.2.2⟩
    · rw [← ok_inj h]; exact ⟨a1.1, a1.2.1, a1.2.2⟩
  · rw [← ok_inj h]; exact ⟨a1.1, a1.2.1, a1.2.2⟩

/-- `duplicate` keeps the retransmission timer, the timer hold, `ece_owed`
and the agreement; it sets `cwr_owed` and `reduced_until = SND.MAX` only when
it starts fast retransmit with ECN on (RFC 3168 section 6.1.2), and keeps
the whole ECN state when it does not. -/
theorem duplicate_ecn {x d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (hmss : x.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece newSack = ok d) :
    d.timers.retransmit = x.timers.retransmit ∧ d.ecn.timer_hold = x.ecn.timer_hold ∧
    d.ecn.ece_owed = x.ecn.ece_owed ∧ d.ecn.enabled = x.ecn.enabled ∧ d.agreed = x.agreed ∧
    ((x.has_rx_ack_window = true → x.last_rx_ack_window = window →
        ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard x.congestion x.send.una) → d.ecn = x.ecn) ∧
    (x.has_rx_ack_window = true → x.last_rx_ack_window = window →
      TcpLayerTopCloseArriveCcSpec.DupFirstGuard x.congestion x.send.una →
      (x.agreed.ecn = .On → d.ecn.cwr_owed = true ∧ d.ecn.reduced_until = x.send.max) ∧
      (x.agreed.ecn = .Off → d.ecn = x.ecn)) := by
  have frame : d.timers.retransmit = x.timers.retransmit ∧ d.agreed = x.agreed := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
      TcpEffect.duplicate_writes iR iM eR eM h
    exact ⟨rfl, rfl⟩
  rcases TcpLayerTopCloseArriveCcSpec.duplicate_cases hmss h with ⟨heard, last, starts⟩ | ⟨other, keeps⟩
  · have ecn : d.ecn = TcpEffect.duplicateEcnState x := starts.ecn
    rw [ecn]
    unfold TcpEffect.duplicateEcnState
    refine ⟨frame.1, ?_, ?_, ?_, frame.2, fun quiet => absurd starts.guard (quiet heard last),
      fun _ _ _ => ⟨fun on => ?_, fun off => ?_⟩⟩
    · split <;> rfl
    · split <;> rfl
    · split <;> rfl
    · change x.incarnation.agreed.ecn = .On at on
      rw [on]
      exact ⟨rfl, rfl⟩
    · change x.incarnation.agreed.ecn = .Off at off
      rw [off]
  · have ecn : d.ecn = x.ecn := keeps.ecn
    rw [ecn]
    exact ⟨frame.1, rfl, rfl, rfl, frame.2, fun _ => rfl,
      fun heard last guard => absurd guard (other heard last)⟩

#print axioms duplicate_ecn

/-- `after_ack` on an ESTABLISHED row returns the row unchanged. -/
theorem after_ack_established {x d : conn.Conn B E} {st : arrive.Step}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (st, d)) (hst : x.state = .Established) :
    d = x := by
  obtain ⟨st', d', hrun, hnot, hfa⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [hrun] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  by_cases hf : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨-, -, -, other⟩ := hfa hf
    exact (other (by change x.state ≠ _; rw [hst]; intro h; cases h)
      (by change x.state ≠ _; rw [hst]; intro h; cases h)
      (by change x.state ≠ _; rw [hst]; intro h; cases h)).2
  · exact (hnot hf).2

/-- `after_ack` returning `.Go` keeps the ECN state, the retransmission timer and
the agreement, unless a CLOSING row enters TIME-WAIT (its timers are cleared);
the LAST-ACK close returns `.Drop`. -/
theorem after_ack_go_ecn {x d : conn.Conn B E}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (.Go, d)) :
    EcnKeep x d ∨ (x.state = .Closing ∧ d.state = .TimeWait) := by
  obtain ⟨st', d', hrun, hnot, hfa⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [hrun] at h
  obtain ⟨hstep, rfl⟩ := Prod.mk.inj (ok_inj h)
  by_cases hf : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨finWait, closing, lastAck, other⟩ := hfa hf
    by_cases isFinWait : x.state = .FinWait1
    · obtain ⟨_, off, on⟩ := finWait isFinWait
      cases idle : x.incarnation.idle with
      | Off => rw [off idle]; unfold TcpEffect.armedFinWait2; split <;> exact Or.inl ⟨rfl, rfl, rfl⟩
      | On =>
        obtain ⟨_, _, rfl, _, _⟩ := on idle
        unfold TcpEffect.armedFinWait2
        split <;> exact Or.inl ⟨rfl, rfl, rfl⟩
    · by_cases isClosing : x.state = .Closing
      · obtain ⟨_, _, rfl, _⟩ := closing isClosing
        exact Or.inr ⟨isClosing, rfl⟩
      · by_cases isLastAck : x.state = .LastAck
        · have hdrop := (lastAck isLastAck).1
          rw [hstep] at hdrop
          cases hdrop
        · rw [(other isFinWait isClosing isLastAck).2]
          exact Or.inl (EcnKeep.refl _)
  · rw [(hnot hf).2]
    exact Or.inl (EcnKeep.refl _)

/-- The SACK entry into fast recovery keeps the state, and either keeps the row
(no entry), or enters
(`EcnEntry`): a row with no recovery moves to fast recovery and, with ECN on,
owes CWR with `reduced_until` at SND.MAX (RFC 3168 section 6.1.2). -/
theorem enter_sack_recovery_ecn {x d : conn.Conn B E} {ece ended newSack : Bool}
    (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended newSack = ok d) :
    ((EcnKeep x d ∧ d.congestion = x.congestion) ∨ EcnEntry x d) ∧ d.state = x.state := by
  cases TcpEffect.enter_sack_recovery_to_run iR iM eR eM h with
  | inRecovery _ => exact ⟨Or.inl ⟨EcnKeep.refl x, rfl⟩, rfl⟩
  | beforeRecover _ dupStep _ _ =>
    obtain ⟨_, _, hr1⟩ := dupStep.exists_shape; subst hr1
    exact ⟨Or.inl ⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩
  | noFlight _ _ _ _ => exact ⟨Or.inl ⟨EcnKeep.refl x, rfl⟩, rfl⟩
  | noLostEdge _ dupStep _ _ _ _ _ _ =>
    obtain ⟨_, _, hr1⟩ := dupStep.exists_shape; subst hr1
    exact ⟨Or.inl ⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩
  | @entered _ _ flight _ maxPrev _ _ self1 self2 self4 self5 _ hr dupStep _ _ _ _ _ _ _ _ capRun clearRun _ budgetRun refreshRun =>
    obtain ⟨dups1, mask1, hr1⟩ := dupStep.exists_shape
    subst hr1
    let row1' : conn.Conn B E := { x with
      incarnation := { x.incarnation with
        cold_mask := mask1,
        send_cold := { x.incarnation.send_cold with sack_dups := dups1 } } }
    have k1 : EcnKeep x self2 ∧ self2.state = x.state := by
      unfold arrive.Conn.cap_successive_loss at capRun
      split at capRun
      · rw [← ok_inj capRun]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      · iterate 3 (obtain ⟨_, _, capRun⟩ := bind_ok_inv capRun)
        obtain ⟨⟨_, _⟩, _, capRun⟩ := bind_ok_inv capRun
        simp only [uncurry_apply_pair] at capRun
        iterate 2 (obtain ⟨_, _, capRun⟩ := bind_ok_inv capRun)
        rw [← ok_inj capRun]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    have k2 : EcnKeep x (TcpEffect.enterSackCapCwnd row1' self2 ece) ∧
        (TcpEffect.enterSackCapCwnd row1' self2 ece).state = x.state := by
      cases ece <;> simpa [TcpEffect.enterSackCapCwnd, EcnKeep] using k1
    have k3 : EcnKeep x self4 ∧ self4.state = x.state := by
      rewrite [conn.Conn.clear_limited_transmit_eq] at clearRun
      rw [← ok_inj clearRun]; exact k2
    obtain ⟨_, bshape⟩ := TcpLayerTopCloseArriveCcSpec.init_recovery_budget_total_spec
      iR iM eR eM _ _ x.incarnation.send.una x.incarnation.send.max
    rw [bshape] at budgetRun
    obtain rfl := ok_inj budgetRun
    obtain ⟨_, mrun, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM _
    rw [mrun] at refreshRun
    obtain rfl := ok_inj refreshRun
    have hEcn : (TcpEffect.enterSackEcnState x (TcpEffect.enterSackPreBudget self4 flight maxPrev)) =
        TcpLayerArrive.sackEntryEcn x.agreed.ecn x.ecn x.send.max := by
      unfold TcpEffect.enterSackEcnState TcpLayerArrive.sackEntryEcn TcpEffect.enterSackPreBudget
      dsimp only
      have ha : self4.incarnation.agreed = x.incarnation.agreed := k3.1.2.2
      have he : self4.incarnation.ecn = x.incarnation.ecn := k3.1.1
      rw [ha, he]
      cases x.incarnation.agreed.ecn <;> rfl
    exact ⟨Or.inr ⟨hEcn, k3.1.2.1, k3.1.2.2, hr, rfl⟩, k3.2⟩

open TcpLayerTopCloseArriveAckSpec (handle_ece_hold EcnHoldSource)

/-- An ECE receive creates a saturated pacing timer only from a bounded
allocation, or retains an existing saturated hold. -/
theorem handle_ece_hold_clock {x d : conn.Conn B E}
    (run : arrive.Conn.handle_ece iR iM eR eM x = ok d)
    (wellFormed : CongestionWf x.congestion x.cc.cubic)
    (rtoBound : x.rtt.rto.val ≤ 60000) {beforeClock afterClock : U64}
    (prior : EcnHoldClock x beforeClock)
    (clockMono : beforeClock.val ≤ afterClock.val)
    (rowClock : x.now.val ≤ afterClock.val) : EcnHoldClock d afterClock := by
  have state : d.state = x.state := by
    obtain ⟨_, _, _, _, _, chosen, _⟩ :=
      TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM x wellFormed
    rw [run] at chosen
    obtain rfl := ok_inj chosen
    rfl
  intro four live held far
  rcases TcpLayerTopCloseArriveAckSpec.handle_ece_hold_source run wellFormed held far with
    ⟨oldHeld, oldFar⟩ | allocated
  · exact (prior (state ▸ four) (state ▸ live) oldHeld oldFar).trans clockMono
  · exact (TcpLayerTopDataGeneralGo.rto_deadline_near_max rtoBound allocated).trans rowClock

#print axioms handle_ece_hold

end Walk
end TcpLayerTopDataGeneralGoSameAckFields
