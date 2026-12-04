import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.Row
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.Read
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice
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

/-! ## Frames: the ECN state, the retransmission timer and the RTT state -/

section Walk

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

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

theorem sack_recovery_tk {x d : conn.Conn B E}
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) : TailKeep x d := by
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
      unfold conn.Conn.clear_limited_transmit at hs3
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

theorem sat_ne_far {a b : U64} (h : a.val + b.val < seq.FAR.val) :
    core.num.U64.saturating_add a b ≠ seq.FAR := by
  intro he
  have := congrArg UScalar.val he
  rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far] at this
  omega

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

/-- `advance_una_inner` keeps the ECN state and the clock, and under the
RFC 3168 section 6.1.2 hold (`timer_hold`, an ECN-Echo at one segment of
window) it moves the retransmission timer only later, to at least now plus
the RTO after the ACK's sample, and keeps it set. -/
theorem advance_una_inner_hold (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {x d : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)} {eb : Bool}
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps eb = ok d)
    (hcms : ColdMaskSound x) (hsend_buf : RingWf lwB x.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE x.sacked (x.send.una.val + 1) x.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ x.send.iss.val) (hiss_hi : x.send.iss.val < seq.LIMIT.val)
    (hiss_una : x.send.iss.val ≤ x.send.una.val)
    (hadv : x.send.una.val < ack.val) (hle : ack.val ≤ x.send.max.val)
    (hmax_lim : x.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf x.congestion x.cc.cubic)
    (hvalid : (RttProofs.config x.rtt_config).Valid) (hbound : (RttProofs.tcp x.rtt).Bounded)
    (hacked_usize :
      min ack.val (match x.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max x.incarnation.send.una.val (x.incarnation.send.iss.val + 1) <
          2 ^ UScalarTy.Usize.numBits) :
    d.ecn = x.ecn ∧ d.now = x.now ∧
    (x.ecn.timer_hold = true →
      x.timers.retransmit.val ≤ d.timers.retransmit.val ∧
      (core.num.U64.saturating_add x.now (TcpLayerTopCloseSpec.connRtoU64 d)).val ≤
        d.timers.retransmit.val ∧
      (d.timers.retransmit = core.num.U64.saturating_add x.now (TcpLayerTopCloseSpec.connRtoU64 d) ∨
        d.timers.retransmit = x.timers.retransmit)) := by
  obtain ⟨d', hrun', -, -, -, -, -, -, -, -, -, hcmsD, -, -, hnowD, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hecnD, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec iR iM eR eM lwB lwE x ack stamps eb
      hcms hsend_buf hsacked hiss_lo hiss_hi hiss_una hadv hle hmax_lim hwf hvalid
      hbound hacked_usize
  have hdd : d' = d := ok_inj (hrun'.symm.trans h)
  subst hdd
  refine ⟨hecnD, hnowD, ?_⟩
  intro hhold
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨acked, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  -- the row before the cold or hot path
  have hy1 : y.timers.retransmit = x.timers.retransmit ∧ y.sacked = x.sacked ∧
      y.incarnation.send.una = ack ∧ y.incarnation.send.max = x.incarnation.send.max ∧
      y.incarnation.congestion = x.incarnation.congestion ∧ y.incarnation.cc = x.incarnation.cc ∧
      y.incarnation.rtt_config = x.incarnation.rtt_config ∧
      (RttProofs.tcp y.incarnation.rtt).Bounded := by
    split at hy
    · unfold arrive.Conn.left_handshake_edge at hy
      simp only [lift, bind_ok] at hy
      obtain ⟨t, ht, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      have htr : (RttProofs.tcp t).Bounded := by
        split at ht
        · obtain ⟨afterHandshake, run, read⟩ :=
            TcpLayerAcceptable.ok_of_spec (RttProofs.tcp_begin_data_spec x.rtt)
          rw [run] at ht
          split at ht
          · rw [← ok_inj ht, read]
            exact RttSpec.FiniteTcp.beginData_bounded (RttProofs.tcp x.rtt) hbound
          · rw [← ok_inj ht]
            exact hbound
        · rw [← ok_inj ht]
          exact hbound
      rw [← ok_inj hy]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, htr⟩
    · rw [← ok_inj hy]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbound⟩
  obtain ⟨yret, ysack, yuna, ymax, ycong, ycc, ycfg, ybound⟩ := hy1
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  -- the cold and hot paths keep the retransmission timer
  have hx1ret : x1.timers.retransmit = x.timers.retransmit := by
    split at hx1
    · obtain ⟨cm, rs, cg, rtt', _, ka, reop, sc, sk, cb, hrun, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
        TcpLayerTopCloseArriveUnaSpec.advance_una_cold_total_spec iR iM eR eM lwE y
          x.incarnation.send.una ack acked stamps eb yuna (by rw [ysack, ymax]; exact hsacked)
          (Nat.le_of_lt hadv) (by rw [ymax]; exact hle) (by rw [ymax]; exact hmax_lim)
          (by rw [ycong, ycc]; exact hwf) (by rw [ycfg]; exact hvalid) ybound
      rw [hrun] at hx1
      rw [← ok_inj hx1]
      exact yret
    · obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      have h2 := sample_from_ack_timer hx2
      obtain ⟨⟨r1, b⟩, -, hx1⟩ := bind_ok_inv hx1
      simp only [uncurry_apply_pair] at hx1
      split at hx1
      · exact (recovery_ack_timer hx1).trans (h2.trans yret)
      · obtain ⟨cg, -, hx1⟩ := bind_ok_inv hx1
        rw [← ok_inj hx1]
        exact h2.trans yret
  -- the tail: the retransmission timer under the hold
  have tail : d'.ecn = x1.ecn ∧ d'.cold_mask = x1.cold_mask ∧ d'.now = x1.now ∧ d'.rtt = x1.rtt ∧
      ((x1.cold_mask &&& conn.COLD_RX) ≠ 0#u8 → x1.ecn.timer_hold = true →
        x1.timers.retransmit.val ≤ d'.timers.retransmit.val ∧
        (core.num.U64.saturating_add x1.now (TcpLayerTopCloseSpec.connRtoU64 x1)).val ≤
          d'.timers.retransmit.val ∧
        (d'.timers.retransmit = core.num.U64.saturating_add x1.now
            (TcpLayerTopCloseSpec.connRtoU64 x1) ∨
          d'.timers.retransmit = x1.timers.retransmit)) := by
    split at h
    · -- SND.MAX acknowledged
      split at h
      · rename_i hrx0
        obtain ⟨after, timer, done⟩ := bind_ok_inv h
        obtain ⟨e1, e2, e3, e4, -⟩ := set_retransmit_vals timer
        rw [← ok_inj done]
        exact ⟨e1, e2, e3, e4, fun hrx _ => absurd hrx0 hrx⟩
      · split at h
        · obtain ⟨rto, hrto, h⟩ := bind_ok_inv h
          rw [TcpLayerTopCloseSpec.rto_ms_spec] at hrto
          have hrv : rto = TcpLayerTopCloseSpec.connRtoU64 x1 := (ok_inj hrto).symm
          subst hrv
          split at h
          · rename_i hcond
            obtain ⟨after, timer, done⟩ := bind_ok_inv h
            obtain ⟨e1, e2, e3, e4, e5⟩ := set_retransmit_vals timer
            rw [← ok_inj done]
            refine ⟨e1, e2, e3, e4, fun _ held => ⟨?_, ?_, Or.inl e5⟩⟩
            · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                Bool.not_eq_true'] at hcond
              rcases hcond with ⟨_, notHeld⟩ | later
              · exact (notHeld held).elim
              · show x1.timers.retransmit.val ≤ after.timers.retransmit.val
                rw [e5]
                exact Nat.le_of_lt later
            · show _ ≤ after.timers.retransmit.val
              rw [e5]
          · rename_i hcond
            rw [← ok_inj h]
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
            refine ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨le_rfl, ?_, Or.inr rfl⟩⟩
            exact Nat.le_of_not_gt hcond.2
        · rename_i hth
          obtain ⟨after, timer, done⟩ := bind_ok_inv h
          obtain ⟨e1, e2, e3, e4, -⟩ := set_retransmit_vals timer
          rw [← ok_inj done]
          exact ⟨e1, e2, e3, e4, fun _ hh => absurd hh hth⟩
    · -- data still outstanding
      obtain ⟨rto, hrto, h⟩ := bind_ok_inv h
      rw [TcpLayerTopCloseSpec.rto_ms_spec] at hrto
      have hrv : rto = TcpLayerTopCloseSpec.connRtoU64 x1 := (ok_inj hrto).symm
      subst hrv
      obtain ⟨after, timer, done⟩ := bind_ok_inv h
      have timed : after.ecn = x1.ecn ∧ after.cold_mask = x1.cold_mask ∧ after.now = x1.now ∧
          after.rtt = x1.rtt ∧
          ((x1.cold_mask &&& conn.COLD_RX) ≠ 0#u8 → x1.ecn.timer_hold = true →
            x1.timers.retransmit.val ≤ after.timers.retransmit.val ∧
            (core.num.U64.saturating_add x1.now (TcpLayerTopCloseSpec.connRtoU64 x1)).val ≤
              after.timers.retransmit.val ∧
            (after.timers.retransmit = core.num.U64.saturating_add x1.now
                (TcpLayerTopCloseSpec.connRtoU64 x1) ∨
              after.timers.retransmit = x1.timers.retransmit)) := by
        split at timer
        · rename_i hrx0
          obtain ⟨e1, e2, e3, e4, -⟩ := set_retransmit_vals timer
          exact ⟨e1, e2, e3, e4, fun hrx _ => absurd hrx0 hrx⟩
        · split at timer
          · split at timer
            · rename_i farAndNotHeld
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at farAndNotHeld
              obtain ⟨e1, e2, e3, e4, _⟩ := set_retransmit_vals timer
              exact ⟨e1, e2, e3, e4, fun _ held => (farAndNotHeld.2 held).elim⟩
            · split at timer
              · rename_i _ later
                obtain ⟨e1, e2, e3, e4, e5⟩ := set_retransmit_vals timer
                refine ⟨e1, e2, e3, e4, fun _ _ => ⟨?_, by rw [e5], Or.inl e5⟩⟩
                rw [e5]
                exact Nat.le_of_lt later
              · rename_i _ notLater
                rw [← ok_inj timer]
                refine ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨le_rfl, ?_, Or.inr rfl⟩⟩
                exact Nat.le_of_not_gt notLater
          · rename_i hth
            obtain ⟨e1, e2, e3, e4, -⟩ := set_retransmit_vals timer
            exact ⟨e1, e2, e3, e4, fun _ hh => absurd hh hth⟩
      obtain ⟨_, _, done⟩ := bind_ok_inv done
      split at done <;> (rw [← ok_inj done]; exact timed)
  obtain ⟨t1, t2, t3, t4, t5⟩ := tail
  have hrto : TcpLayerTopCloseSpec.connRtoU64 x1 = TcpLayerTopCloseSpec.connRtoU64 d' := by
    unfold TcpLayerTopCloseSpec.connRtoU64; rw [t4]
  have hnow : x1.now = x.now := t3.symm.trans hnowD
  have hecnD' : d'.ecn = x.ecn := hecnD
  have hhold1 : x1.ecn.timer_hold = true := by rw [← t1, hecnD']; exact hhold
  have hrx : (x1.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
    rw [← t2]
    exact cold_rx_of_hold hcmsD (by rw [hecnD']; exact hhold)
  obtain ⟨m1, m2, m3⟩ := t5 hrx hhold1
  rw [hx1ret] at m1 m3
  rw [hrto, hnow] at m2 m3
  exact ⟨m1, m2, m3⟩

#print axioms advance_una_inner_hold

/-! ## The ACK check of the advancing slice -/

/-- The ACK check on an ESTABLISHED row whose ACK moves SND.UNA, for the ECN
state and the retransmission timer, read from the translated `accept_ack`
for either controller, with ECN on or off and in or outside fast recovery:
`ece_owed` kept; a `handle_ece` cut (`eceCut`: ECN agreed, ECN-Echo on the
segment, outside the window of the last reduction, RFC 3168 section 6.1.2)
owes CWR and sets `reduced_until` to SND.MAX, and without a cut both are
kept, unless the SACK entry into fast recovery leaves its marker
(`SackEntryMark`: with ECN on, CWR owed and `reduced_until` at SND.MAX); the hold is kept and a cut at one segment of window sets it; while the
hold is on, the retransmission timer moved only later, is at least now plus
the RTO after the ACK, and is set. `hclock`: now plus the RTO is below
`seq.FAR`, so the timer `handle_ece` arms is finite. -/
theorem accept_ack_ecn_walk (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hcms : ColdMaskSound c) (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hmlim : c.send.max.val < seq.LIMIT.val)
    (hwfc : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid) (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (notTimeWait : c.state ≠ .TimeWait)
    (hiss_una : c.send.iss.val ≤ c.send.una.val)
    (hgo : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (.Go, c2))
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val) :
    c2.ecn.ece_owed = c.ecn.ece_owed ∧
    (eceCut c seg →
      (c2.ecn.cwr_owed = true ∧ c2.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send) ∨
        SackEntryMark c c2 ack) ∧
    (¬ eceCut c seg →
      (c2.ecn.cwr_owed = c.ecn.cwr_owed ∧ c2.ecn.reduced_until = c.ecn.reduced_until) ∨
        SackEntryMark c c2 ack) ∧
    (c.ecn.timer_hold = true → c2.ecn.timer_hold = true) ∧
    (eceCut c seg → c.congestion.cwnd.val ≤ c.congestion.mss.val → c2.ecn.timer_hold = true) ∧
    (c2.state ≠ .TimeWait → c2.ecn.timer_hold = true →
      ((c.timers.retransmit ≠ seq.FAR ∨ c.ecn.timer_hold = true) →
        c.timers.retransmit.val ≤ c2.timers.retransmit.val) ∧
      (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c2)).val ≤
        c2.timers.retransmit.val) ∧
    (c2.congestion.recovery = .Fast →
      ¬ (c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val) →
      c.agreed.ecn = .On →
      (c.congestion.recovery = .Fast → c.congestion.recover.val < ack.val →
        ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64) →
      SackEntryMark c c2 ack) := by
  have hlim : c.send.una.val < seq.LIMIT.val := by omega
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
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
  -- the row after the SACK step
  have hself1 : self1.ecn = c.ecn ∧ self1.timers = c.timers ∧ self1.congestion = c.congestion ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.send.iss = c.send.iss ∧
      self1.send.fin = c.send.fin ∧
      self1.now = c.now ∧ self1.rtt = c.rtt ∧ self1.rtt_config = c.rtt_config ∧
      self1.agreed.ecn = c.agreed.ecn ∧ self1.cc = c.cc ∧ self1.state = c.state ∧
      self1.send_buffer = c.send_buffer ∧ ColdMaskSound self1 ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked (self1.send.una.val + 1) self1.send.max.val ∧
      self1.send_cold.loss_flight = c.send_cold.loss_flight := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := bind_ok_inv h1
      obtain ⟨learned', sk, segments, mask, hrun, hinv, -, -, hsound⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsound, hinv, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hsacked, rfl⟩
      exact hcms
  obtain ⟨e1ecn, e1tim, e1cong, e1una, e1max, e1iss, e1fin, e1now, e1rtt, e1cfg, e1agr, e1cc, _,
    e1buf, e1cms, e1runs, e1lf⟩ := hself1
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hee : e = self1.agreed.ecn ∧ (b2 = true ↔ self1.agreed.ecn = .On) := by
    cases hk : self1.agreed.ecn <;> rw [hk] at he <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj he) <;> simp
  obtain ⟨hee1, hee2⟩ := hee
  subst hee1
  have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
      conn.Conn B E) = self1 := rfl
  obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at hb3
  have hb3e := (ok_inj hb3).symm
  subst hb3e
  have hece : (ecnOn c && ((seg.flags &&& arrive.ECE) != 0#u8)) =
      (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) := by
    congr 1
    cases hk : b2
    · cases hc' : c.agreed.ecn
      · simp [ecnOn, hc']
      · exfalso
        have := hee2.mpr (by rw [e1agr, hc'])
        rw [hk] at this; cases this
    · have := hee2.mp hk
      rw [e1agr] at this
      simp [ecnOn, this]
  have hblock : eceBlock c seg = (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) := hece
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  rw [hs1eta] at h2
  have hwf1 : CongestionWf self1.congestion self1.cc.cubic := by rw [e1cong, e1cc]; exact hwfc
  -- `handle_ece` (RFC 3168 section 6.1.2)
  have hcut1 : eceCut c seg →
      self1.incarnation.ecn.reduced_until.val ≤ self1.incarnation.send.una.val ∧
      self1.incarnation.ecn.reduced_until.val < (TcpLayerTier1.eceDataEnd self1.incarnation.send).val := by
    intro hc
    have q1 : self1.incarnation.ecn = c.incarnation.ecn := e1ecn
    have q2 : self1.incarnation.send.una = c.incarnation.send.una := e1una
    rw [q1, q2, TcpLayerTier1.eceDataEnd_congr e1fin e1max]
    exact ⟨Nat.le_of_not_gt (fun below => hc.2 (Or.inr (Or.inl below))),
      Nat.lt_of_not_ge (fun covered => hc.2 (Or.inr (Or.inr covered)))⟩
  have hguard1 : ¬ eceCut c seg → eceBlock c seg = true →
      (self1.incarnation.send.una.val = self1.incarnation.send.iss.val ∨
        self1.incarnation.send.una.val < self1.incarnation.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd self1.incarnation.send).val ≤ self1.incarnation.ecn.reduced_until.val) := by
    intro hnc hb
    have hg : c.incarnation.send.una.val = c.incarnation.send.iss.val ∨
        c.incarnation.send.una.val < c.incarnation.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.incarnation.send).val ≤ c.incarnation.ecn.reduced_until.val := by
      by_contra hng
      exact hnc ⟨hb, hng⟩
    have q1 : self1.incarnation.ecn = c.incarnation.ecn := e1ecn
    have q2 : self1.incarnation.send.una = c.incarnation.send.una := e1una
    have q3 : self1.incarnation.send.iss = c.incarnation.send.iss := e1iss
    rw [q1, q2, q3, TcpLayerTier1.eceDataEnd_congr e1fin e1max]
    exact hg
  have hself2 : self2.send = self1.send ∧ self2.sacked = self1.sacked ∧
      self2.send_buffer = self1.send_buffer ∧ self2.now = self1.now ∧ self2.rtt = self1.rtt ∧
      self2.rtt_config = self1.rtt_config ∧ self2.state = self1.state ∧
      ColdMaskSound self2 ∧ CongestionWf self2.congestion self2.cc.cubic ∧
      self2.ecn.ece_owed = self1.ecn.ece_owed ∧
      (self1.ecn.timer_hold = true → self2.ecn.timer_hold = true) ∧
      ((self1.timers.retransmit ≠ seq.FAR ∨ self1.ecn.timer_hold = true) →
        self1.timers.retransmit.val ≤ self2.timers.retransmit.val) ∧
      (eceCut c seg → self2.ecn.cwr_owed = true ∧ self2.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send) ∧
      (¬ eceCut c seg → self2.ecn.cwr_owed = self1.ecn.cwr_owed ∧
        self2.ecn.reduced_until = self1.ecn.reduced_until) ∧
      (eceCut c seg → c.congestion.cwnd.val ≤ c.congestion.mss.val →
        self2.ecn.timer_hold = true) := by
    by_cases hb : (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) = true
    · simp only [hb, ↓reduceIte] at h2
      obtain ⟨ho1, ho2, -⟩ := handle_ece_hold h2
      obtain ⟨rg, rc, rsame⟩ := TcpLayerSackEcn.handle_ece_rfc iR iM eR eM self1 self2 h2
      obtain ⟨cm, tm, cg, ecn', cb, hrun, hwf', -, hsnd, -, -, -, -, _, -, -, -, hmono, -⟩ :=
        TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM self1 hwf1
      have hcutv : eceCut c seg → self2.ecn.cwr_owed = true ∧
          self2.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send ∧
          (c.congestion.cwnd.val ≤ c.congestion.mss.val → self2.ecn.timer_hold = true) := by
        intro hc
        obtain ⟨g1, g2⟩ := hcut1 hc
        have hne : self1.incarnation.send.una ≠ self1.incarnation.send.iss := fun e => by
          have h1 := congrArg UScalar.val e
          have h2 : self1.send.una.val = c.send.una.val := congrArg UScalar.val e1una
          have h3 : self1.send.iss.val = c.send.iss.val := congrArg UScalar.val e1iss
          exact TcpLayerTopDataGeneralGoSameAckFields.eceCut_una_ne_iss hc (by
            change self1.send.una.val = self1.send.iss.val at h1; omega)
        obtain ⟨r1, r2, r3, -⟩ := rc hne g1 g2
        refine ⟨r1, r2.trans (TcpLayerTier1.eceDataEnd_congr e1fin e1max), fun hcw => (r3 ?_).1⟩
        have q : self1.incarnation.congestion = c.incarnation.congestion := e1cong
        rw [q]; exact hcw
      have hkeep : ¬ eceCut c seg → self2 = self1 := by
        intro hnc
        exact (hguard1 hnc (by rw [hblock]; exact hb)).elim
          (fun e => rsame (UScalar.eq_of_val_eq e)) rg
      rw [hrun] at h2
      obtain rfl := ok_inj h2
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsnd e1cms, hwf', ho1, ho2, hmono,
        fun hc => ⟨(hcutv hc).1, (hcutv hc).2.1⟩, fun hnc => ?_,
        fun hc hcw => (hcutv hc).2.2 hcw⟩
      rw [hkeep hnc]
      exact ⟨rfl, rfl⟩
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := ok_inj h2
      have hnc : ¬ eceCut c seg := fun hc => hb (by rw [← hblock]; exact hc.1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, e1cms, hwf1, rfl, id, fun _ => le_refl _,
        fun hc => absurd hc hnc, fun _ => ⟨rfl, rfl⟩, fun hc => absurd hc hnc⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, _, f8, f9, f10, f11, f12, f14, f15, f16⟩ := hself2
  -- `advance_una_inner`
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hadv3 : ((self2.incarnation.send.una < ack) && (ack <= self2.incarnation.send.max)) =
      true := by
    rw [show self2.incarnation.send.una = c.incarnation.send.una from
        (congrArg conn.Sending.una f1).trans e1una,
      show self2.incarnation.send.max = c.incarnation.send.max from
        (congrArg conn.Sending.max f1).trans e1max]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte] at h3
  have hu2 : self2.incarnation.send.una.val = c.send.una.val :=
    congrArg UScalar.val ((congrArg conn.Sending.una f1).trans e1una)
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨d1, d2, d3⟩ := advance_una_inner_hold lwB lwE h3 f8
    (by rw [f3, e1buf]; exact hsend_buf) (by rw [f2, f1]; exact e1runs)
    (by rw [f1, e1iss]; exact hiss_lo) (by rw [f1, e1iss]; omega)
    (by rw [f1, e1iss, e1una]; exact hiss_una) (by rw [f1, e1una]; exact hadv)
    (by rw [f1, e1max]; exact hle) (by rw [f1, e1max]; omega) f9
    (by rw [f6, e1cfg]; exact hvalid) (by rw [f5, e1rtt]; exact hbound)
    (by omega)
  -- the SACK entry into recovery, the window, the zero-window probe, idle and `after_ack`
  have hcg2 : self2.agreed = self1.agreed ∧
      self2.congestion.recovery = self1.congestion.recovery ∧
      self2.congestion.recover = self1.congestion.recover := by
    by_cases hb : (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) = true
    · simp only [hb, ↓reduceIte] at h2
      obtain ⟨⟨-, fr, fy, -⟩, -, -, -, -, -, ag, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.handle_ece_cc h2 hwf1
      exact ⟨ag, fy, fr⟩
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := ok_inj h2
      exact ⟨rfl, rfl, rfl⟩
  have hlf2 : self2.send_cold.loss_flight = c.send_cold.loss_flight := by
    by_cases hb : (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) = true
    · simp only [hb, ↓reduceIte] at h2
      rw [(TcpLayerTopDataGeneralGoAdvCongCc.handle_ece_cc h2 hwf1).2.2.1]; exact e1lf
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := ok_inj h2
      exact e1lf
  -- the advance leaves fast recovery only on a partial ACK in fast recovery (RFC 6582 section 3.2)
  have hnotfast3 : (c.congestion.recovery = .Fast → c.congestion.recover.val < ack.val →
        ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64) →
      self3.congestion.recovery = .Fast →
      c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val := by
    intro hsum h3f
    have hrec2 : self2.congestion.recovery = c.congestion.recovery := by rw [hcg2.2.1, e1cong]
    have hrc2 : self2.congestion.recover = c.congestion.recover := by rw [hcg2.2.2, e1cong]
    by_cases hf : c.congestion.recovery = .Fast
    · refine ⟨hf, Nat.le_of_not_lt fun hgt => ?_⟩
      have hf2 : self2.congestion.recovery = .Fast := hrec2.trans hf
      have hs2 : self2.congestion.recover.val < ack.val →
          ack.val + max self2.send_cold.loss_flight.val 1 < 2 ^ 64 := by
        intro _; rw [hlf2]; exact hsum hf hgt
      have full := (TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_fast h3 hf2 (Or.inr f8.2)
        hs2).2.1 (by rw [hrc2]; exact hgt)
      rw [full.1] at h3f; cases h3f
    · exfalso
      have hnf2 : self2.congestion.recovery ≠ .Fast := by rw [hrec2]; exact hf
      by_cases hb : (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) = true
      · rw [hb] at h3
        have e := (TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_ece h3 hnf2).1
        rw [e] at h3f; cases h3f
      · rw [Bool.eq_false_iff.mpr hb] at h3
        obtain ⟨bytes, cg, hcg, hd, -⟩ :=
          TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_cc h3 f9.1 hnf2 f8.2
        rw [hd] at h3f
        rcases hcg with hopen | ⟨-, hshape⟩
        · have heq := (TcpLayerTopDataGeneralGoAdvCong.open_ack_step hopen).1
          have hr : cg.recovery = .None := by rw [heq]
          rw [hr] at h3f; cases h3f
        · have hr : cg.recovery = .None := by rw [hshape.1]
          rw [hr] at h3f; cases h3f
  have keeps3 := TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3
  have hmax3 : self3.send.max = c.send.max :=
    keeps3.2.2.2.2.2.2.trans ((congrArg conn.Sending.max f1).trans e1max)
  have hagr3 : self3.agreed.ecn = c.agreed.ecn := by
    rw [keeps3.2.2.2.2.2.1, hcg2.1]; exact e1agr
  have huna3 : self3.send.una = ack :=
    (TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3).2.2
  -- a partial ACK in fast recovery keeps fast recovery (RFC 6582 section 3.2 step 3)
  have hpart : c.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val →
      self3.congestion.recovery = .Fast := by
    intro hf hle'
    have hf2 : self2.congestion.recovery = .Fast := by rw [hcg2.2.1, e1cong]; exact hf
    have hle2 : ack.val ≤ self2.congestion.recover.val := by rw [hcg2.2.2, e1cong]; exact hle'
    exact ((TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_fast h3 hf2 (Or.inr f8.2)
      (fun hg => absurd hle2 (Nat.not_le_of_lt hg))).1 hle2).1
  obtain ⟨entered, entryRun, hgo⟩ := bind_ok_inv hgo
  have e9 : entered = self3 ∨
      (TcpLayerTopDataGeneralGoSameAckFields.EcnEntry self3 entered ∧
        entered.timers.retransmit = self3.timers.retransmit ∧ entered.rtt = self3.rtt ∧
        self3.send.una.val < self3.send.max.val) := by
    split at entryRun
    · split at entryRun
      · split at entryRun
        · rcases (enter_sack_recovery_tk entryRun).1 with k | ⟨k, kt, kr⟩
          · exact Or.inl k
          · rcases enter_sack_recovery_una entryRun with hd | hlt
            · have e := k.2.2.2.2
              rw [hd, k.2.2.2.1] at e
              cases e
            · exact Or.inr ⟨k, kt, kr, hlt⟩
        · exact Or.inl (ok_inj entryRun).symm
      · exact Or.inl (ok_inj entryRun).symm
    · exact Or.inl (ok_inj entryRun).symm
  have e9t : entered.timers.retransmit = self3.timers.retransmit ∧ entered.rtt = self3.rtt := by
    rcases e9 with k | ⟨-, kt, kr, -⟩
    · rw [k]; exact ⟨rfl, rfl⟩
    · exact ⟨kt, kr⟩
  have e9o : entered.ecn.ece_owed = self3.ecn.ece_owed ∧
      entered.ecn.timer_hold = self3.ecn.timer_hold := by
    rcases e9 with k | ⟨k, -⟩
    · rw [k]; exact ⟨rfl, rfl⟩
    · rw [k.1]
      unfold TcpLayerArrive.sackEntryEcn
      split <;> exact ⟨rfl, rfl⟩
  have hrest : c2.ecn = entered.ecn ∧ (c2.state ≠ .TimeWait → TailKeep entered c2) ∧
      c2.congestion.recovery = entered.congestion.recovery := by
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have e4 : TailKeep entered self4 ∧ self4.congestion = entered.congestion := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        have k := take_window_tk h4
        exact ⟨⟨k.1, k.2.1, k.2.2⟩, (TcpLayerTopDataGeneralGoReactCong.take_window_cong h4).1⟩
      · rw [← ok_inj h4]; exact ⟨TailKeep.refl _, rfl⟩
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : TailKeep self4 self5 ∧ self5.congestion = self4.congestion := by
      split at h5
      · exact ⟨zwp_acked_tk h5, (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong h5).1⟩
      · rw [← ok_inj h5]; exact ⟨TailKeep.refl _, rfl⟩
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : TailKeep self5 self6 ∧ self6.congestion = self5.congestion := by
      split at h6
      · obtain ⟨idl, w, hrun, -⟩ :=
          TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← ok_inj h6]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      · rw [← ok_inj h6]; exact ⟨TailKeep.refl _, rfl⟩
    have early := (e4.1.trans e5.1).trans e6.1
    have after := after_ack_go_ecn hgo
    have acong := (TcpLayerTopDataGeneralGoReactCong.after_ack_cong hgo).1
    exact ⟨after.1.trans early.1, fun notTimeWait => early.trans (after.2 notTimeWait),
      by rw [acong, e6.2, e5.2, e4.2]⟩
  -- the entry's marker (RFC 3168 section 6.1.2), with ECN on
  have hmark : TcpLayerTopDataGeneralGoSameAckFields.EcnEntry self3 entered →
      self3.send.una.val < self3.send.max.val → c.agreed.ecn = .On → SackEntryMark c c2 ack := by
    intro k hlt hon
    have hc2r : c2.congestion.recovery = .Fast := hrest.2.2.trans k.2.2.2.2
    have hecn2 : c2.ecn = TcpLayerArrive.sackEntryEcn self3.agreed.ecn self3.ecn self3.send.max :=
      hrest.1.trans k.1
    rw [hagr3, hon, hmax3] at hecn2
    refine ⟨⟨hc2r, fun hfl => ?_⟩, ?_, hon, congrArg conn.EcnState.cwr_owed hecn2,
      congrArg conn.EcnState.reduced_until hecn2⟩
    · have e := hpart hfl.1 hfl.2
      rw [k.2.2.2.1] at e
      cases e
    · rw [huna3, hmax3] at hlt; exact hlt
  -- without the marker the ACK check's tail keeps the ECN state
  have hsplit : c2.ecn = self3.ecn ∨ SackEntryMark c c2 ack := by
    rcases e9 with k | ⟨k, -, -, hlt⟩
    · left; rw [hrest.1, k]
    · by_cases hon : c.agreed.ecn = .On
      · exact Or.inr (hmark k hlt hon)
      · left
        rw [hrest.1, k.1, hagr3]
        cases hk : c.agreed.ecn <;> first | rfl | exact absurd hk hon
  refine ⟨?_, fun hc => ?_, fun hnc => ?_, fun h => ?_, fun hc hcw => ?_, fun notTimeWait h => ?_,
    fun hentF hnp hon hsum => ?_⟩
  · rw [hrest.1, e9o.1, d1, f10, e1ecn]
  · rcases hsplit with hk | hm
    · left; rw [hk, d1]; exact f14 hc
    · exact Or.inr hm
  · rcases hsplit with hk | hm
    · left
      rw [hk, d1]
      obtain ⟨g1, g2⟩ := f15 hnc
      rw [g1, g2, e1ecn]
      exact ⟨rfl, rfl⟩
    · exact Or.inr hm
  · rw [hrest.1, e9o.2, d1]; exact f11 (by rw [e1ecn]; exact h)
  · rw [hrest.1, e9o.2, d1]; exact f16 hc hcw
  · obtain ⟨-, k2', k3'⟩ := hrest.2.1 notTimeWait
    have k2 := k2'.trans e9t.1
    have k3 := k3'.trans e9t.2
    have hrto2 : TcpLayerTopCloseSpec.connRtoU64 c2 = TcpLayerTopCloseSpec.connRtoU64 self3 := by
      unfold TcpLayerTopCloseSpec.connRtoU64
      rw [k3]
    have hh2 : self2.ecn.timer_hold = true := by rw [← d1, ← e9o.2, ← hrest.1]; exact h
    obtain ⟨m1, m2, _⟩ := d3 hh2
    have hn2 : self2.now = c.now := f4.trans e1now
    rw [hn2] at m2
    rw [k2, hrto2]
    refine ⟨?_, m2⟩
    intro prior
    have old : self1.timers.retransmit ≠ seq.FAR ∨ self1.ecn.timer_hold = true := by
      rw [e1tim, e1ecn]
      exact prior
    rw [← e1tim]
    exact (f12 old).trans m1
  · rcases e9 with k | ⟨k, -, -, hlt⟩
    · exfalso
      have h3f : self3.congestion.recovery = .Fast := by
        rw [← k, ← hrest.2.2]; exact hentF
      exact hnp (hnotfast3 hsum h3f)
    · exact hmark k hlt hon

/-- An advancing ACK preserves or sets ECN state through the complete ACK check.
The SYN acknowledgment may update the window and connection state before
entering the shared `accept_ack` walk. -/
theorem adv_ecn_walk (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hcms : c.state ≠ .SynReceived → ColdMaskSound c) (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hmlim : c.send.max.val < seq.LIMIT.val)
    (hwfc : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid) (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (notTimeWait : c.state ≠ .TimeWait) (issUna : c.send.iss.val ≤ c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val) :
    c2.ecn.ece_owed = c.ecn.ece_owed ∧
    (eceCut c seg →
      (c2.ecn.cwr_owed = true ∧ c2.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send) ∨
        SackEntryMark c c2 ack) ∧
    (¬ eceCut c seg →
      (c2.ecn.cwr_owed = c.ecn.cwr_owed ∧ c2.ecn.reduced_until = c.ecn.reduced_until) ∨
        SackEntryMark c c2 ack) ∧
    (c.ecn.timer_hold = true → c2.ecn.timer_hold = true) ∧
    (eceCut c seg → c.congestion.cwnd.val ≤ c.congestion.mss.val → c2.ecn.timer_hold = true) ∧
    (c2.state ≠ .TimeWait → c2.ecn.timer_hold = true →
      ((c.timers.retransmit ≠ seq.FAR ∨ c.ecn.timer_hold = true) →
        c.timers.retransmit.val ≤ c2.timers.retransmit.val) ∧
      (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c2)).val ≤
        c2.timers.retransmit.val) ∧
    (c2.congestion.recovery = .Fast →
      ¬ (c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val) →
      c.agreed.ecn = .On →
      (c.congestion.recovery = .Fast → c.congestion.recover.val < ack.val →
        ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64) →
      SackEntryMark c c2 ack) := by
  obtain ⟨low, lowRun, lowVal⟩ := TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.send.una
    c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have window :
      ∃ pos wnd, seq.lift_seq c.recv.next seg.seq = ok pos ∧
        (core.convert.num.FromU64U16.from seg.window <<< c.agreed.send_shift) = ok wnd := by
    have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
    obtain ⟨pos, lifted, _⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.recv.next seg.seq (by omega))
    obtain ⟨wnd, scaled, _⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift shift
    exact ⟨pos, wnd, lifted, scaled⟩
  by_cases synReceived : c.state = .SynReceived
  · obtain ⟨pos, wnd, position, scaled⟩ := window
    obtain ⟨mw, cm, _, _, _, mask, wrapper⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_syn_recv_accept_spec
        iR iM eR eM c seg sack sack_len ack low wnd pos hlift lowRun inside synReceived hadv
        position scaled
    let prepared : conn.Conn B E := { c with
      incarnation.state := match c.send.fin with | .None => .Established | _ => .FinWait1,
      changed := true, incarnation.cold_mask := cm,
      incarnation.send := { c.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } }
    have live : prepared.state ≠ .TimeWait := by
      cases hfin : c.send.fin <;> simp [prepared, hfin]
    rw [wrapper] at hgo
    exact accept_ack_ecn_walk lwB lwE (c := prepared) mask hsend_buf hsacked hiss_lo hmlim hwfc
      hvalid hbound hflight live issUna hgo hadv hle
  · obtain ⟨ordinary, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
      iR iM eR eM c seg sack sack_len ack low hlift lowRun inside synReceived
    by_cases same : c.send.una = c.send.iss
    · obtain ⟨pos, wnd, position, scaled⟩ := window
      obtain ⟨cm, _, _, mask, wrapper⟩ := initial ⟨same, hadv⟩ wnd pos position scaled
      let prepared : conn.Conn B E := { c with
        incarnation.cold_mask := cm,
        incarnation.send := { c.send with
          window := wnd, wl1 := pos, wl2 := ack,
          max_window := if wnd > c.send.max_window then wnd else c.send.max_window } }
      rw [wrapper] at hgo
      exact accept_ack_ecn_walk lwB lwE (c := prepared) mask hsend_buf hsacked hiss_lo hmlim hwfc
        hvalid hbound hflight notTimeWait issUna hgo hadv hle
    · rw [ordinary (fun h => same h.1)] at hgo
      exact accept_ack_ecn_walk lwB lwE (hcms synReceived) hsend_buf hsacked hiss_lo hmlim hwfc hvalid hbound
        hflight notTimeWait issUna hgo hadv hle

#print axioms adv_ecn_walk

end Walk

/-! ## `ecn_sync` on the advancing slice, from the run -/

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

/-- `RowMatchesInc.ecn_sync` of the processed row on the ESTABLISHED, accepted,
pre-FIN slice whose ACK moves SND.UNA to `ack`, for either controller, with
ECN on or off, the ECN-Echo taken or not, in or outside fast recovery. The
record's new log is the receive, its RTT sample and urgent report
(`headEs`), a congestion record, and `cwndReduced` exactly on a `handle_ece`
cut (`eceCut`, RFC 3168 section 6.1.2). Premises beyond the slice's:

* `hoff`: a row with ECN off owes no ECN-Echo (`rows.ecn_off`);
* `hmay`: a cut answers an ECN-Echo on a connection that may mark
  (`ecnMayMark`, RFC 3168 section 6.1.1);
* `hclock`, `hclock'`: now plus the old and the processed row's RTO is below
  `seq.FAR`;
* `hrto'`: the processed row's RTO is at least the RTO the new log gives
  (the processed row's `rto_sync`, `TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync`);
* `hno_ent`: the ACK check does not take the SACK entry into fast recovery
  (`TcpLayerTopDataGeneralGoAdvCongCc.advEntered`), whose marker this log does
  not record. -/
theorem adv_ecn_sync_slice_any (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat}
    {cv : CongestionVars}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hmay : eceCut c sg → ecnMayMark inc.proto = true)
    (hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv] ++ optCwnd (decide (eceCut c sg)) t))).rto ≤
        (c'.rtt.rto.val : Rat))
    (hno_ent : ¬ (c2.congestion.recovery = .Fast ∧
      ¬ (c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val)))
    (hcv : cv.cwnd = c'.congestion.cwnd.val) :
    Fld.ecn_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv] ++ optCwnd (decide (eceCut c sg)) t))) := by
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  obtain ⟨view, sameRtt, -, sameTimer, est2, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  obtain ⟨-, -, -, -, -, finKept, -⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback lwB lwE env hest hgo hlift hadv view
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, -, -, -, -, -, -, -, vst, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle
      hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  obtain ⟨tc1, tc2, tc3, tc4⟩ := tailEcnCe_cwr c2 sg ce
  rw [← tecn] at tc1 tc2 tc3 tc4
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (outside (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, iss2, una2, max2, -, -, -, -, -, agr2, -⟩ := inside range
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  -- the ACK check's ECN state and retransmission timer
  obtain ⟨w1, w2, w3, w4, w7, timing, -⟩ :=
    adv_ecn_walk lwB lwE (fun _ => env.cold) env.send_buf env.sacked env.iss_lo env.max_lim env.cong
      env.rtt_valid env.rtt_bounded env.flight_le env.next_lim env.send_shift
      (by rcases hest.1 with he | he <;> rw [he] <;> intro no <;> cases no) env.iss_le_una hgo hlift hadv range.2
  have w6 := timing (by rcases est2.takesText hest.takesText with e | e | e <;> rw [e] <;> intro no <;> cases no)
  have hrto2 : TcpLayerTopCloseSpec.connRtoU64 c2 = TcpLayerTopCloseSpec.connRtoU64 c' := by
    unfold TcpLayerTopCloseSpec.connRtoU64; rw [sameRtt]
  have hsat : (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c2)).val =
      min (c.now.val + c'.rtt.rto.val) seq.FAR.val := by
    rw [hrto2, TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
      TcpLayerTopDataGeneralGo.connRtoU64_val_far]
    by_cases fits : c'.rtt.rto.val ≤ seq.FAR.val
    · rw [Nat.min_eq_left fits]
    · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge fits)),
        Nat.min_eq_right (Nat.le_add_left _ _),
        Nat.min_eq_right (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge fits))
          (Nat.le_add_left _ _))]
  have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hcut_of : x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ eceGuard c →
      eceCut c sg := by
    intro hece hon hng
    refine ⟨?_, hng⟩
    unfold eceBlock ecnOn
    rw [hon, ece_bit, ← hfl]
    simp [hece]
  have hsig : eceCut c sg → congestionSignal inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv])) = true := by
    intro hc
    exact ece_cut_signal hfl hact (headEs_advQuiet t optRtt optUrg cv) hc (hmay hc)
  -- the data end passes ISS: SND.UNA does, and the ACK moves it below SND.MAX
  have hdeU : c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val := by
    have hackMax := range.2
    cases hf : c.send.fin with
    | None => rw [TcpLayerTier1.eceDataEnd_of_fin_none hf]; omega
    | Queued => rw [TcpLayerTier1.eceDataEnd_of_fin_queued hf]; omega
    | Sent y => rw [TcpLayerTier1.eceDataEnd_val_of_sent hf]; omega
  -- without a new reduction the receive's own entries keep the last reduction
  have hquiet : decide (eceCut c sg) = false → x.seg.header.flags.ece = true →
      c.agreed.ecn = .On → (c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) := fun hr hece hon => by
    by_contra hng
    exact absurd (hcut_of hece hon (fun g => g.elim (fun e => by omega) hng)) (of_decide_eq_false hr)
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
  have hcw : decide (eceCut c sg) = false → x.seg.header.flags.ece = true →
      c.agreed.ecn = .On → c.congestion.recovery ≠ .Fast →
      c.congestion.cwnd.val ≤ cv.cwnd := by
    intro hr hece hon hnf
    have quiet : c2.congestion.recovery ≠ .Fast := fun h2 => hno_ent ⟨h2, fun h => hnf h.1⟩
    have h2 := TcpLayerTopDataGeneralGoAdvCongCc.adv_ece_guard_cwnd lwE env.sacked
      (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong
      (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) env.next_lim
      env.send_shift hgo hlift hadv range.2 hnf hon (by rw [← hfl]; exact hece) quiet
      (hquiet hr hece hon)
    have h3 : cv.cwnd = c.congestion.cwnd.val := by rw [hcv, vcong, h2]
    omega
  refine adv_ecn_sync_row hm hft (by rcases hest.1 with he | he <;> rw [he] <;> intro impossible <;> cases impossible)
    (Or.inl hestL) hact hsyn env.snd_una
    (by rw [vsend, una2']; exact huna') hxt (headEs_advQuiet t optRtt optUrg cv)
    (by rw [tagr, agr2]) (by rw [vsend, una2']; exact Nat.le_of_lt hadv)
    (by rw [vsend, una2']; have := env.flight_le; omega) (by rw [vsend, max2]) finKept
    (hiu.trans_le env.una_le_max)
    ?_ hoff ?_ ?_ ?_ hrto' ?_ (by rw [vsend, iss2])
    (by rw [vst]; rcases est2.takesText hest.takesText with e | e | e <;> rw [e] <;> intro impossible <;> cases impossible) (fun _ => hdeU)
    (adv_noNew_of_row hm hft (Or.inl hestL) hnew (fun _ => hquiet) (fun _ => hcw))
  · -- ECN-Echo owed
    rw [tc4, hcex, hfl, w1]
    have hon : ecnOn c2 = ecnOn c := by unfold ecnOn; rw [agr2]
    have hb : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = ecnOn c := by
      rw [agr2]; unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
    rw [hon, hb]
  · -- CWR owed and the reduction window
    by_cases hc : eceCut c sg
    · right
      obtain ⟨a1, a2⟩ := (w2 hc).resolve_right (fun hm => hno_ent hm.1)
      exact ⟨decide_eq_true hc, by rw [tc1]; exact a1, by rw [tc2]; exact a2, hsig hc⟩
    · left
      obtain ⟨a1, a2⟩ := (w3 hc).resolve_right (fun hm => hno_ent hm.1)
      exact ⟨decide_eq_false hc, by rw [tc1]; exact a1, by rw [tc2]; exact a2⟩
  · -- the hold kept
    intro h
    rw [tc3]; exact w4 h
  · -- the timer under the hold moved only later
    intro _ h
    rw [sameTimer]
    exact (w6 (w4 h)).1 (Or.inr h)
  · -- an ECN-Echo at one segment of window sets the hold and resets the timer
    intro _ hece hon hng hcw
    have hh2 := w7 (hcut_of hece hon hng) hcw
    refine ⟨by rw [tc3]; exact hh2, ?_⟩
    have hr := (w6 hh2).2
    rw [hsat] at hr
    rw [sameTimer]
    exact_mod_cast hr

#print axioms adv_ecn_sync_slice_any

/-- `adv_ecn_sync_slice_any` on an ACK without a `handle_ece` cut, for the
record's log of `TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_slice_any`:
the receive, its RTT sample and urgent report, and a congestion record. -/
theorem adv_ecn_sync_slice_nocut (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat}
    {cv : CongestionVars}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hnc : ¬ eceCut c sg)
    (hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv]))).rto ≤ (c'.rtt.rto.val : Rat))
    (hno_ent : ¬ (c2.congestion.recovery = .Fast ∧
      ¬ (c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val)))
    (hcv : cv.cwnd = c'.congestion.cwnd.val) :
    Fld.ecn_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv]))) := by
  have hlog : (headEs t optRtt optUrg ++ [Entry.congestion t cv] ++
      optCwnd (decide (eceCut c sg)) t : List (Entry Msg)) =
      headEs t optRtt optUrg ++ [Entry.congestion t cv] := by
    rw [decide_eq_false hnc, TcpLayerTopDataProcBurst.optCwnd_false, List.append_nil]
  have h := adv_ecn_sync_slice_any (l := l) (l' := l') (nm' := nm') (m := m) (t := t)
    (optRtt := optRtt) (optUrg := optUrg) (cv := cv) lwB lwE env hm hwf hruns hroom hle
    hedge hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu hact hcex hxt
    hlift hadv huna' hoff (fun hc => absurd hc hnc) (by rw [hlog]; exact hrto') hno_ent hcv
  rw [hlog] at h
  exact h

#print axioms adv_ecn_sync_slice_nocut

end Slice

end TcpLayerTopDataGeneralGoAdvEcn
