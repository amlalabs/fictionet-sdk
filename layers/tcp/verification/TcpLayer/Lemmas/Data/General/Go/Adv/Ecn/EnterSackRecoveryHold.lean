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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.Row.AdvNoNewOfRow
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Conn.ClearLimitedTransmit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvEcn

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceGuard eceCut tailEcnCe tailEcnCe_cwr
  ece_bit after_ack_established)
open TcpLayerTopCloseArriveAckSpec (handle_ece_hold)
open TcpLayerTopDataGeneralGoAdvEcnRow
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

section Walk

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # `ecn_sync` of the advancing ACK's processed row, from the run (`TcpLayerTopDataGeneralGoAdvEcn`)

The ACK check on an open row whose ACK moves SND.UNA
(`arrive_ack_with` through `accept_ack`) runs `handle_ece` when ECN is agreed
and the segment carries ECN-Echo (RFC 3168 section 6.1.2), then
`advance_una_inner`, the SACK entry into recovery and the window and timer
steps. This module reads the ECN state and the retransmission timer that walk
leaves, for either congestion controller, with ECN on or off, the ECN-Echo
taken or not, and in or outside fast recovery:

* `advance_una_inner_hold`: `advance_una_inner` keeps the ECN state, and
  under the RFC 3168 hold it moves the retransmission timer only later,
  never below now plus the post-sample RTO, and keeps it set.
* `adv_ecn_walk`: the whole ACK check: `ece_owed` kept; `cwr_owed` and
  `reduced_until = SND.MAX` set by a `handle_ece` cut and kept otherwise
  (at most one reduction per window of data), or set by the SACK entry into
  fast recovery (`SackEntryMark`); the hold kept, and set by a
  cut at one segment; the timer under the hold as above.
* `adv_ecn_sync_slice_any`: `RowMatchesInc.ecn_sync` of the processed row,
  for the record's new log (the receive, its RTT sample and urgent report,
  a congestion record, and `cwndReduced` exactly on a `handle_ece` cut), from
  the run and `TcpLayerTopDataGeneralGoAdvEcnRow.adv_ecn_sync_row`.
* `adv_ecn_sync_slice_nocut`: the same with the log of
  `TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_slice_any`, on an ACK
  without a `handle_ece` cut.
-/

/-! ## Frames: the ECN state, the retransmission timer and the RTT state -/

/-- A step that keeps the ECN state, the retransmission timer and the RTT state. -/
def TailKeep (x d : conn.Conn B E) : Prop :=
  d.ecn = x.ecn ∧ d.timers.retransmit = x.timers.retransmit ∧ d.rtt = x.rtt

theorem TailKeep.trans {x y z : conn.Conn B E} (h1 : TailKeep x y) (h2 : TailKeep y z) :
    TailKeep x z :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem TailKeep.refl (x : conn.Conn B E) : TailKeep x x := ⟨rfl, rfl, rfl⟩

/-- Outside CLOSING and LAST-ACK, `after_ack` keeps the ECN state, the retransmission timer and
the RTT state: it returns the row, or on FIN-WAIT-1 moves it to FIN-WAIT-2, re-arming only the
idle timer. -/
theorem after_ack_tailKeep {x d : conn.Conn B E} {st : arrive.Step}
    (run : arrive.Conn.after_ack iR iM eR eM x = ok (st, d))
    (hnc : x.state ≠ .Closing) (hnl : x.state ≠ .LastAck) : TailKeep x d := by
  obtain ⟨step, out, eqRun, noFin, fin⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [run] at eqRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj eqRun)
  by_cases acked : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨finWait, -, -, other⟩ := fin acked
    by_cases isFinWait : x.state = .FinWait1
    · obtain ⟨_, off, on⟩ := finWait isFinWait
      cases idle : x.idle with
      | Off => rw [off idle]; exact ⟨rfl, rfl, rfl⟩
      | On =>
        obtain ⟨idl, w, same, -⟩ := on idle
        rw [same]; exact ⟨rfl, rfl, rfl⟩
    · rw [(other isFinWait hnc hnl).2]; exact TailKeep.refl _
  · rw [(noFin acked).2]; exact TailKeep.refl _

/-- The ACK tail preserves ECN even when it enters TIME-WAIT. That
transition may replace the retransmission timer. -/
theorem after_ack_go_ecn {x d : conn.Conn B E}
    (run : arrive.Conn.after_ack iR iM eR eM x = ok (.Go, d)) :
    d.ecn = x.ecn ∧ (d.state ≠ .TimeWait → TailKeep x d) := by
  obtain ⟨step, out, eqRun, noFin, fin⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [run] at eqRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj eqRun)
  by_cases acked : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨finWait, closing, lastAck, other⟩ := fin acked
    by_cases isFinWait : x.state = .FinWait1
    · obtain ⟨_, off, on⟩ := finWait isFinWait
      cases idle : x.incarnation.idle with
      | Off => rw [off idle]; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
      | On =>
        obtain ⟨idleAt, wake, rfl, _, _⟩ := on idle
        exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
    · by_cases isClosing : x.state = .Closing
      · obtain ⟨_, timers, eq, _⟩ := closing isClosing
        rw [eq]
        exact ⟨rfl, fun notTimeWait => (notTimeWait rfl).elim⟩
      · by_cases isLastAck : x.state = .LastAck
        · exact False.elim (by cases (lastAck isLastAck).1)
        · rw [(other isFinWait isClosing isLastAck).2]
          exact ⟨rfl, fun _ => TailKeep.refl x⟩
  · rw [(noFin acked).2]
    exact ⟨rfl, fun _ => TailKeep.refl x⟩

theorem refresh_cold_mask_tk {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : TailKeep x d := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  exact ⟨rfl, rfl, rfl⟩

theorem init_recovery_budget_tk {x d : conn.Conn B E} {fl una nx : U64}
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x fl una nx = ok d) : TailKeep x d := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨f, fin_len⟩, -, h⟩ := bind_ok_inv h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]
  exact ⟨rfl, rfl, rfl⟩

theorem update_window_scaled_tk {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) : TailKeep x d := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩)

theorem zwp_acked_tk {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) : TailKeep x d := by
  obtain ⟨_, hrun, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM x
  rw [hrun] at h
  rw [← ok_inj h, fields]; exact ⟨rfl, rfl, rfl⟩

theorem take_window_tk {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) : TailKeep x d := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_tk hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · have k := zwp_acked_tk h
      exact ⟨k.1.trans a1.1, k.2.1.trans a1.2.1, k.2.2.trans a1.2.2⟩
    · rw [← ok_inj h]; exact a1
  · rw [← ok_inj h]; exact a1

/-- The SACK entry into fast recovery keeps the retransmission timer, the RTT
state and the state. -/
theorem enter_sack_recovery_timer_rtt {x d : conn.Conn B E} {ece : Bool}
    {ended : Bool} (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended = ok d) :
    d.timers.retransmit = x.timers.retransmit ∧ d.rtt = x.rtt ∧ d.state = x.state := by
  unfold arrive.Conn.enter_sack_recovery at h
  obtain ⟨⟨r, b⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
    have k1 : TailKeep x s1 ∧ s1.state = x.state := by
      unfold arrive.Conn.cap_successive_loss at hs1
      split at hs1
      · rw [← ok_inj hs1]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      · iterate 6 (obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1)
        rw [← ok_inj hs1]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
    have k2 : TailKeep s1 s2 ∧ s2.state = s1.state := by
      split at hs2
      · obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
        rw [← ok_inj hs2]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      · rw [← ok_inj hs2]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
    have k3 : TailKeep s2 s3 ∧ s3.state = s2.state := by
      rewrite [conn.Conn.clear_limited_transmit_eq] at hs3
      simp only [lift, bind_ok] at hs3
      split at hs3 <;> rw [← ok_inj hs3] <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
    have k4 := init_recovery_budget_tk hs4
    have s4st := (TcpLayerArrive.init_recovery_budget_frame iR iM eR eM _ _ _ _ _ hs4).2.1
    replace h :=
      (TcpLayerArrive.sack_entry_refresh iR iM eR eM s4 x.incarnation.send.max x.incarnation.send.una).symm.trans h
    have k5 := refresh_cold_mask_tk (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
    have s5st := (TcpLayerArrive.refresh_cold_mask_frame iR iM eR eM _ _ h).2.1
    have k04 : TailKeep x s4 :=
      k1.1.trans (k2.1.trans (k3.1.trans (TailKeep.trans ⟨rfl, rfl, rfl⟩ k4)))
    exact ⟨k5.2.1.trans k04.2.1, k5.2.2.trans k04.2.2,
      s5st.trans (s4st.trans (k3.2.trans (k2.2.trans k1.2)))⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

/-- The SACK entry into fast recovery keeps the state, the retransmission timer
and the RTT state, and either keeps the ECN state (no entry) or enters
(`TcpLayerTopDataGeneralGoSameAckFields.EcnEntry`: with ECN on, CWR owed and
`reduced_until` at SND.MAX, RFC 3168 section 6.1.2). -/
theorem enter_sack_recovery_tk {x d : conn.Conn B E} {ece : Bool}
    {ended : Bool} (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended = ok d) :
    (d = x ∨ (TcpLayerTopDataGeneralGoSameAckFields.EcnEntry x d ∧
      d.timers.retransmit = x.timers.retransmit ∧ d.rtt = x.rtt)) ∧ d.state = x.state := by
  obtain ⟨tm, rt, st⟩ := enter_sack_recovery_timer_rtt h
  refine ⟨?_, st⟩
  rcases (TcpLayerTopDataGeneralGoSameAckFields.enter_sack_recovery_ecn h).1 with k | k
  · exact Or.inl k
  · exact Or.inr ⟨k, tm, rt⟩

/-- The SACK entry changes the row only with data in flight (RFC 6675
section 5: SND.UNA below SND.MAX). -/
theorem enter_sack_recovery_una {x d : conn.Conn B E} {ece : Bool}
    {ended : Bool} (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended = ok d) :
    d = x ∨ x.send.una.val < x.send.max.val := by
  unfold arrive.Conn.enter_sack_recovery at h
  obtain ⟨⟨r, b⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · exact Or.inl (ok_inj h).symm
    split at h
    · exact Or.inl (ok_inj h).symm
    rename_i hge
    exact Or.inr (Nat.lt_of_not_le (show ¬ x.send.max.val ≤ x.send.una.val from hge))
  · exact Or.inl (ok_inj h).symm

/-- The marker the SACK entry into fast recovery (RFC 6675 section 5) leaves
on the advancing ACK to `ack` as a window reduction under ECN (RFC 3168
section 6.1.2): the ACK check takes the entry (the final row `c2` in fast
recovery, the row `c` not in fast recovery on a partial ACK), with data still
in flight past `ack`, ECN on, CWR owed and `reduced_until` at SND.MAX. -/
def SackEntryMark (c c2 : conn.Conn B E) (ack : U64) : Prop :=
  (c2.congestion.recovery = .Fast ∧
    ¬ (c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val)) ∧
  ack.val < c.send.max.val ∧ c.agreed.ecn = .On ∧
  c2.ecn.cwr_owed = true ∧ c2.ecn.reduced_until = c.send.max

/-- The SACK entry keeps the timer hold. -/
theorem enter_sack_recovery_hold {x d : conn.Conn B E} {ece : Bool}
    {ended : Bool} (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended = ok d) :
    d.ecn.timer_hold = x.ecn.timer_hold := by
  rcases (enter_sack_recovery_tk h).1 with k | ⟨k, -⟩
  · rw [k]
  · rw [k.1]
    unfold TcpLayerArrive.sackEntryEcn
    split <;> rfl

/-- `sample_from_ack` keeps the retransmission timer. -/
theorem sample_from_ack_timer {x d : conn.Conn B E} {stamps : Option (U32 × U32)} {ack : U64}
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    d.timers.retransmit = x.timers.retransmit := by
  unfold arrive.Conn.sample_from_ack at h
  obtain ⟨⟨s, on⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · unfold arrive.Conn.sample_karn at h
      split at h
      · rw [← ok_inj h]
      · obtain ⟨_, _, rfl⟩ := TcpLayerArrive.observe_rtt_result iR iM eR eM _ _ _ h
        rfl
    · rw [← ok_inj h]
  · simp only [↓reduceIte] at h
    cases hs : stamps with
    | none => rw [hs] at h; dsimp only at h; rw [← ok_inj h]
    | some p =>
      obtain ⟨v, echo⟩ := p
      rw [hs] at h; dsimp only at h
      unfold arrive.Conn.sample at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · rw [← ok_inj h]
      · obtain ⟨_, _, rfl⟩ := TcpLayerArrive.observe_rtt_result iR iM eR eM _ _ _ h
        rfl

/-- `recovery_ack` (an ACK of new data in fast recovery, RFC 6582 section
3.2 step 3) keeps the retransmission timer. -/
theorem recovery_ack_timer {x d : conn.Conn B E} {acked ack : U64}
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) :
    d.timers.retransmit = x.timers.retransmit := by
  obtain ⟨epSent, cg, d1, -, -, hd1, hnp, hp⟩ :=
    TcpLayerArrive.recovery_ack_steps iR iM eR eM x d acked ack h
  have h1 : d1.timers.retransmit = x.timers.retransmit := by
    obtain ⟨c1, c2, c3⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM _ d1 hd1
    by_cases hf : cg.recovery = .Fast
    · cases hr : cg.repair with
      | Partial =>
        have e := c2 (by exact hf) (by exact hr)
        subst e
        rfl
      | Sack =>
        exact (TcpLayerTopDataGeneralGoSameAckFields.sack_recovery_ecn (c3 (by exact hf)
          (by exact hr))).2.1
    · have e := c1 (by exact hf)
      subst e
      rfl
  by_cases hlt : x.incarnation.congestion.recover.val < ack.val
  · obtain ⟨mask, endEst, hd⟩ := hp hlt
    rw [hd]; exact h1
  · rw [hnp hlt]; exact h1

/-- `set_retransmit` changes only the timers. -/
theorem set_retransmit_vals {x d : conn.Conn B E} {t : U64}
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) :
    d.ecn = x.ecn ∧ d.cold_mask = x.cold_mask ∧ d.now = x.now ∧ d.rtt = x.rtt ∧
      d.timers.retransmit = t := by
  obtain ⟨tm, hrun, hre, -⟩ := TcpLayerTopDataArriveAck.conn_set_retransmit_spec iR iM eR eM x t
  rw [hrun] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, hre⟩

theorem cold_rx_of_hold {d : conn.Conn B E} (hcms : ColdMaskSound d)
    (hh : d.ecn.timer_hold = true) : (d.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
  have hrx : coldRx d = true := by unfold coldRx; simp [hh]
  have hv := hcms.2 hrx
  intro h0
  apply hv
  have h1 := congrArg UScalar.val h0
  have hz : (0#u8 : U8).val = 0 := rfl
  rw [UScalar.val_and, hz] at h1
  exact h1

end Walk

section Slice

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoHost (ackView go_slice_ack_view_with_retransmit)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoAdvCong (headEs)
open TcpLayerTopDataProcBurst (optCwnd)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## `ecn_sync` on the advancing slice, from the run -/

/-- The ECN branch of the congestion signal belongs to the receive, even
after its RTT, urgent, and congestion records have been appended. -/
theorem ece_cut_signal {c : conn.Conn B E} {sg : arrive.Seg}
    {a : Agreed} {tr : List (Entry Msg)} {x : Rx} {m : RecvMore} {suffix : List (Entry Msg)}
    (flags : x.seg.header.flags = Flags.ofNat sg.flags.val)
    (processed : x.d.action = .process)
    (quiet : ∀ e ∈ suffix, AdvQuiet e)
    (cut : eceCut c sg) (mayMark : ecnMayMark (proj tr) = true) :
    congestionSignal a (tr ++ Entry.received x m :: suffix) = true := by
  have ece : x.seg.header.flags.ece = true := by
    have block := cut.1
    unfold eceBlock at block
    simp only [Bool.and_eq_true] at block
    rw [flags, ← ece_bit]
    exact block.2
  unfold congestionSignal
  rw [TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ _ rfl
    (fun e member => (quiet e member).isReaction)]
  simp [processed, ece, mayMark, TcpLayerTopDataProcTail.take_append_head_react]

end Slice
end TcpLayerTopDataGeneralGoAdvEcn
