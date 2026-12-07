import FictionetLayerTcp
import TcpLayer.Effect.Ring.Clear
import TcpProtoSpec
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Cubic
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import TcpSegmentRfc
import TcpProtoSpec.Lookup
import TcpSerialEquivalence
import Sockets.Spec.Core
import TcpLayer.Lemmas.SackEcn.EarlyFirstHoleSpec
import TcpLayer.Lemmas.SackEcn.FillSackRfc
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Conn.ReopenStateHasSaved
import TcpLayer.Effect.Conn.ClearLimitedTransmit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerSackEcn

/-- Abstract real-arithmetic `TcpProtoSpec.Cubic.State` view of a `conn.Conn`'s
congestion and CUBIC fields. Written as a local notation so no theorem signature
mentions a package-local definition (required by `#rfc_acceptance`). -/
local notation "cubicState⟦" c "⟧" =>
  ({ cwnd := ((congestion.Congestion.cwnd (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     ssthresh := ((congestion.Congestion.ssthresh (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     smss := ((congestion.Congestion.mss (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     wMax := ((congestion.Cubic.w_max (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     cwndPrior := ((congestion.Cubic.cwnd_prior (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     cwndEpoch := ((congestion.Cubic.cwnd_epoch (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     wEst := ((congestion.Cubic.w_est (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     k := ((congestion.Cubic.k_ms (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ) / 1000,
     tEpoch := ((congestion.Cubic.t_epoch (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ) / 1000,
     epochActive := congestion.Cubic.epoch_active (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c))),
     fastConvergence := congestion.Cubic.fast_convergence (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c))),
     inTimeout := match congestion.Congestion.recovery (conn.Incarnation.congestion (conn.Conn.incarnation c)) with
       | congestion.Recovery.Timeout => true | _ => false } :
    TcpProtoSpec.Cubic.State)

/-- Row `i` of a list of rows of a run table; a place past the list reads as
the empty run. A local notation, so no theorem signature mentions a
package-local definition (required by `#rfc_acceptance`). -/
local notation "row⟦" l ", " i "⟧" =>
  (Option.getD (l[i]?) ({ start := 0#u64, «end» := 0#u64 } : assemble.Run))

/-! ## 4. `plan_resend_sack_rfc` and `plan_resend_rfc` (RFC 5681 §3.2 / RFC 6582 §3.2 / RFC 6675) -/

/-- RFC 5681 §3.2 / RFC 6582 §3.2 / RFC 6675: `output.Conn.plan_first` plans a
retransmission of at most `send_mss` octets lying within `[send.una, send.max]`
(when `send.una ≤ send.max`); when SACKed ranges are held with an unsacked hole
`[h_start, h_end)` at or after `max una (min rxt max)` (the first position past
`HighRxt`), it retransmits selectively from `h_start` within `[h_start, h_end)`.
The scoreboard is read through the storage, whose law is `lw`. -/
theorem plan_resend_sack_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (pl : output.Plan)
    (hle : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) :
    pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
    c.incarnation.send.una.val ≤ pl.seq.val ∧
    pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val ∧
    ((c.incarnation.send.window = 0#u64 ∧ c.incarnation.send.next = c.incarnation.send.una ∧
        c.incarnation.send.una.val < c.incarnation.send.max.val ∧
        c.incarnation.congestion.recovery = .None ∧
        pl.seq = c.incarnation.send.una ∧ pl.text.val = 1) ∨
    (0 < c.sacked.len.val →
      ∀ frm h_start h_end,
        frm.val = max c.incarnation.send.una.val (min c.incarnation.send_cold.rxt.val c.incarnation.send.max.val) →
        assemble.first_hole (lw.view c.sacked.rows) c.sacked.len frm c.incarnation.send.max =
          ok (h_start, h_end) →
        h_start.val < h_end.val →
        pl.seq = h_start ∧ pl.seq.val + pl.text.val ≤ h_end.val)) := by
  have hdm_bound : ∀ (c' : conn.Conn B E) (dm : U64), c'.agreed = c.agreed →
      output.Conn.data_mss iR iM eR eM c' = ok dm → dm.val ≤ c.incarnation.agreed.send_mss.val := by
    intro c' dm hag hdm
    have hsm : c'.incarnation.agreed.send_mss = c.incarnation.agreed.send_mss := congrArg (·.send_mss) hag
    rw [← hsm]
    unfold output.Conn.data_mss at hdm
    simp only [lift, bind_ok] at hdm
    split at hdm
    · obtain rfl := ok_inj hdm; exact Nat.le_refl _
    · unfold output.Conn.data_mss_cold at hdm
      obtain ⟨_, _, hdm⟩ := bind_ok_inv hdm
      simp only [lift, bind_ok] at hdm
      split at hdm
      · obtain rfl := ok_inj hdm; exact Nat.le_refl _
      · obtain ⟨_, _, hdm⟩ := bind_ok_inv hdm
        obtain ⟨extra, _, hdm⟩ := bind_ok_inv hdm
        have := sub0_val hdm; omega
  unfold output.Conn.plan_first at h
  obtain ⟨⟨r0, b0⟩, hr0, h⟩ := bind_ok_inv h
  obtain ⟨u0, -, h⟩ := bind_ok_inv h
  obtain ⟨d0, hd0, h⟩ := bind_ok_inv h
  split at h
  · -- The zero-window probe: one octet at SND.UNA.
    rename_i hc
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    have hd_le := hdm_bound _ d0 rfl hd0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hw, hn⟩, hum'⟩, hb0⟩, _⟩, hdpos⟩ := hc
    have hrec : c.incarnation.congestion.recovery = .None := by
      cases hrc : c.incarnation.congestion.recovery
      · rfl
      all_goals (rw [hrc] at hr0; simp at hr0; obtain ⟨_, hb⟩ := hr0; subst hb; cases hb0)
    have hd1 : 0 < d0.val := hdpos
    have hum'' : c.incarnation.send.una.val < c.incarnation.send.max.val := hum'
    refine ⟨?_, Nat.le_refl _, ?_, Or.inl ⟨hw, hn, hum'', hrec, rfl, rfl⟩⟩
    · show (1#u64).val ≤ _
      simp; omega
    · show c.incarnation.send.una.val + (1#u64).val ≤ _
      simp; omega
  obtain ⟨m, hm, h⟩ := bind_ok_inv h
  have hmv := TcpEffect.min64_val hm
  obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
  have hfrmv := TcpEffect.max64_val hfrm
  obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
  have hhole' : assemble.first_hole (lw.view c.sacked.rows) c.sacked.len frm c.incarnation.send.max = ok (hs, he) := by
    match (TcpEffect.runs_first_hole_effect _ _ _ _ _ _).mp hhole with
    | .mk (asRef := href) (hole := hf) =>
      rw [lw.as_ref] at href
      obtain rfl := ok_inj href
      exact hf
  obtain ⟨h1, h2, h3, -⟩ :=
    early_first_hole_spec _ c.sacked.len frm c.incarnation.send.max hs he (by omega) hhole'
  obtain ⟨⟨start, avail⟩, hpair, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨room, _, h⟩ := bind_ok_inv h
  obtain ⟨dm, hdm, h⟩ := bind_ok_inv h
  have hdm_le : dm.val ≤ c.incarnation.agreed.send_mss.val := by
    unfold output.Conn.data_mss at hdm
    simp only [lift, bind_ok] at hdm
    split at hdm
    · obtain rfl := ok_inj hdm; exact Nat.le_refl _
    · unfold output.Conn.data_mss_cold at hdm
      obtain ⟨_, _, hdm⟩ := bind_ok_inv hdm
      simp only [lift, bind_ok] at hdm
      split at hdm
      · obtain rfl := ok_inj hdm; exact Nat.le_refl _
      · obtain ⟨_, _, hdm⟩ := bind_ok_inv hdm
        obtain ⟨extra, _, hdm⟩ := bind_ok_inv hdm
        have := sub0_val hdm; omega
  obtain ⟨text0, htext0, h⟩ := bind_ok_inv h
  have htext0_val := TcpEffect.min64_val htext0
  obtain ⟨text, htext, h⟩ := bind_ok_inv h
  have htext_val : text.val ≤ min avail.val dm.val := by
    have := TcpEffect.min64_val htext; omega
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · have hpl_eq : p = pl := Option.some.inj (ok_inj h)
    subst hpl_eq
    have hpl_fields : p.seq = start ∧ p.text = text := by
      unfold output.Conn.plan_again at hp
      obtain ⟨fin, -, hp⟩ := bind_ok_inv hp
      obtain ⟨flags, -, hp⟩ := bind_ok_inv hp
      split at hp
      · obtain ⟨flags1, -, hp⟩ := bind_ok_inv hp
        have hpl := ok_inj hp
        rw [← hpl]; exact ⟨rfl, rfl⟩
      · have hpl := ok_inj hp
        rw [← hpl]; exact ⟨rfl, rfl⟩
    rw [hpl_fields.1, hpl_fields.2]
    split at hpair
    · rename_i hcond
      have hltv : hs.val < he.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
      obtain ⟨_, _, hpair⟩ := bind_ok_inv hpair
      obtain ⟨_, _, hpair⟩ := bind_ok_inv hpair
      obtain ⟨held, _, hpair⟩ := bind_ok_inv hpair
      obtain ⟨diff, hdiff, hpair⟩ := bind_ok_inv hpair
      have hdiffv := (sub_ok he hs diff hdiff).2
      obtain ⟨av, hav, hpair⟩ := bind_ok_inv hpair
      have havv := TcpEffect.min64_val hav
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hpair)
      refine ⟨by omega, by omega, by omega, Or.inr ?_⟩
      intro _ frm' hs' he' hfrm' hhole'' _
      have hfrm_eq : frm' = frm := UScalar.eq_of_val_eq (by omega)
      subst hfrm_eq
      rw [hhole'] at hhole''
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hhole'')
      exact ⟨rfl, by omega⟩
    · rename_i hcond
      obtain ⟨i, hi, hpair⟩ := bind_ok_inv hpair
      have hiv := sub0_val hi
      obtain ⟨_, _, hpair⟩ := bind_ok_inv hpair
      obtain ⟨av, hav, hpair⟩ := bind_ok_inv hpair
      have havv := TcpEffect.min64_val hav
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hpair)
      refine ⟨by omega, Nat.le_refl _, by omega, Or.inr ?_⟩
      intro hlen_pos frm' hs' he' hfrm' hhole'' hlt'
      have hfrm_eq : frm' = frm := UScalar.eq_of_val_eq (by omega)
      subst hfrm_eq
      rw [hhole'] at hhole''
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hhole'')
      have hboth : (decide (c.sacked.len > 0#usize) && decide (hs < he)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlen_pos, hlt'⟩
      exact absurd hboth hcond

/-! ## 5. `retransmit_timeout_clears_sack_rfc` (RFC 2018 §5.1 / RFC 6298 §3 / RFC 3168 §6.1.2) -/

/-- RFC 2018 §5.1 (`TimeoutResendOk`), RFC 6298 §3 (Karn), and RFC 3168 §6.1.2:
An RTO with outstanding bytes clears the SACK scoreboard, Karn tracking,
and ECN timer hold. It resets the resend cursor and queues CWR when ECN is
agreed. An RTO waiting for the first segment to reach the lower layer instead
preserves the send and loss-recovery state, until R2 closes the row. -/
theorem retransmit_timeout_clears_sack_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (now : U64)
    (h : output.Conn.retransmit_timeout iR iM eR eM c now = ok c') :
    (c.incarnation.state = conn.State.SynReceived ∧
      (c'.incarnation.state = conn.State.TimeWait ∨ c'.incarnation.state = conn.State.Listen ∨
        (c'.incarnation.state = conn.State.Closed ∧ c'.reports.close = conn.CloseReport.Normal))) ∨
    (c'.sacked.len = 0#usize ∧
     ((c'.incarnation.state = conn.State.Closed ∧ c'.reports.close = conn.CloseReport.Aborted) ∨
      (c'.incarnation.karn.active = false ∧
       c'.incarnation.ecn.timer_hold = false ∧
       (c'.incarnation.resend = conn.Resend.No ∨
         (c'.incarnation.resend = conn.Resend.First ∧ c.incarnation.send.una ≠ c.incarnation.send.iss ∧
           c.incarnation.send.window = 0#u64)) ∧
       c'.incarnation.send.next = (if c.incarnation.send.una = c.incarnation.send.iss then c.incarnation.send.iss else c.incarnation.send.una) ∧
       (¬ (c.incarnation.send.una ≠ c.incarnation.send.iss ∧ c.incarnation.send.window = 0#u64) →
         c.incarnation.agreed.ecn = conn.Ecn.On →
         c'.incarnation.ecn.cwr_owed = true ∧ c'.incarnation.ecn.reduced_until = c.incarnation.send.max)))) ∨
    (c.incarnation.send.max = c.incarnation.send.una ∧ c'.incarnation.state = c.incarnation.state ∧ c'.sacked = c.sacked ∧
      c'.incarnation.karn = c.incarnation.karn ∧
      c'.incarnation.ecn = { c.incarnation.ecn with reduced_until :=
        (TcpLayerTier1.waitingFirstReducedUntil c.send (decide (c.send.una = c.send.iss))) } ∧
      c'.incarnation.resend = c.incarnation.resend ∧
      c'.incarnation.send = c.incarnation.send ∧
      c'.incarnation.congestion = { c.incarnation.congestion with recover := c.incarnation.send.una }) := by
  unfold output.Conn.retransmit_timeout at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have fields : cleared = { c with incarnation := { c.incarnation with
      cold_mask := cleared.cold_mask, send_cold := cleared.send_cold } } := by
    rewrite [conn.Conn.clear_limited_transmit_eq] at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun]
  rw [fields] at h
  dsimp only at h
  obtain ⟨since, -, h⟩ := bind_ok_inv h
  obtain ⟨elapsed, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, r2⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨b, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, b1, b2, _, r⟩, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨⟨s_st, b3⟩, hst_eq, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have hs_eq : s_st = c.incarnation.state ∧ (b3 = true ↔ c.incarnation.state = .SynReceived) := by
      cases hcst : c.incarnation.state <;> rw [hcst] at hst_eq <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst_eq) <;> simp
    obtain ⟨rfl, hb3_iff⟩ := hs_eq
    obtain ⟨hasSaved, readSaved, h⟩ := bind_ok_inv h
    split at h
    · rename_i hrtw
      simp only [Bool.and_eq_true] at hrtw
      have hsynr : c.incarnation.state = .SynReceived := hb3_iff.mp hrtw.1.1
      rw [hrtw.2] at readSaved
      have hsome : c.reopen.saved.isSome = true := by
        cases hs : c.reopen.saved <;> simp [conn.ReopenState.has_saved_eq, hs] at readSaved ⊢
      obtain ⟨saved, hs⟩ := Option.isSome_iff_exists.mp hsome
      unfold arrive.Conn.restore_time_wait_at at h
      obtain ⟨self1, hrtw_eq, h⟩ := bind_ok_inv h
      unfold arrive.Conn.restore_time_wait at hrtw_eq
      simp only [hs, lift, bind_ok, TcpEffect.ring_clear_eq, TcpEffect.runs_clear_eq] at hrtw_eq
      obtain ⟨_, -, hrtw_eq⟩ := bind_ok_inv hrtw_eq
      obtain ⟨settled, settledRun, hrtw_eq⟩ := bind_ok_inv hrtw_eq
      have hsettled : settled.incarnation.state = .TimeWait := by
        rw [TcpLayerSettleIdle.settle_idle_eq] at settledRun
        rw [← ok_inj settledRun]
      obtain ⟨self1', hself1', hrtw_eq⟩ := bind_ok_inv hrtw_eq
      obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM settled self1' hself1'
      have hs1_eq := ok_inj hrtw_eq
      obtain ⟨b4, -, h⟩ := bind_ok_inv h
      split at h
      · unfold arrive.Conn.close_row at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
        have hc' := ok_inj h
        rw [← hc']
        exact Or.inl ⟨hsynr, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · have hc' := ok_inj h
        rw [← hc', ← hs1_eq, hm]
        exact Or.inl ⟨hsynr, Or.inl hsettled⟩
    · obtain ⟨b4, hb4_eq, h⟩ := bind_ok_inv h
      have hb4_iff : b4 = true ↔ c.incarnation.state = .SynReceived := by
        cases hcst : c.incarnation.state <;> rw [hcst] at hb4_eq <;> simp [← ok_inj hb4_eq]
      obtain ⟨⟨o_op, b5⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      split at h
      · rename_i hlis
        have hsynr : c.incarnation.state = .SynReceived := hb4_iff.mp (by simp only [Bool.and_eq_true] at hlis; exact hlis.1)
        unfold arrive.Conn.listen_again at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        have hc' := ok_inj h
        rw [← hc']
        exact Or.inl ⟨hsynr, Or.inr (Or.inl rfl)⟩
      · obtain ⟨r1, -, h⟩ := bind_ok_inv h
        obtain ⟨r3, -, h⟩ := bind_ok_inv h
        obtain ⟨r4, -, h⟩ := bind_ok_inv h
        obtain ⟨r5, hr5, h⟩ := bind_ok_inv h
        rw [TcpEffect.runs_clear_eq] at hr5
        have hr5' := ok_inj hr5
        unfold arrive.Conn.close_row at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
        have hc' := ok_inj h
        rw [← hc', ← hr5']
        exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
  · by_cases waiting : c.incarnation.send.max = c.incarnation.send.una
    · simp only [waiting, ↓reduceIte, output.Conn.backoff_waiting_first, uncurry_apply_pair] at h
      have marker := TcpLayerTier1.waiting_first_ecn_read c.send (decide (c.send.una = c.send.iss))
      rw [show c.send.max = c.send.una from waiting] at marker
      rw [marker, bind_ok] at h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, h1, h⟩ := bind_ok_inv h
        obtain ⟨_, _, _, u1⟩ := TcpLayerTier1.arm_idle_update iR iM eR eM _ _ h1
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, h2, h⟩ := bind_ok_inv h
          obtain ⟨_, _, _, _, u2⟩ := TcpLayerTier1.keep_alive_due_update iR iM eR eM _ _ _ h2
          obtain ⟨_, _, _, u3⟩ := TcpLayerTier1.arm_idle_update iR iM eR eM _ _ h
          rw [u3, u2, u1]
          exact Or.inr (Or.inr ⟨waiting, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        · rw [← ok_inj h, u1]
          exact Or.inr (Or.inr ⟨waiting, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · rw [← ok_inj h]
        exact Or.inr (Or.inr ⟨waiting, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · simp only [waiting, ite_false] at h
      obtain ⟨e, he, h⟩ := bind_ok_inv h
      rw [TcpEffect.runs_clear_eq] at he
      have he' := ok_inj he
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨p1, p2⟩, -, h⟩ := bind_ok_inv h
      obtain ⟨beyond, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨ag, cg, b3, cc', _⟩, hcong, h⟩ := bind_ok_inv h
      obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
      obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ hself1
      obtain ⟨rtt', -, h⟩ := bind_ok_inv h
      obtain ⟨next', hnext', h⟩ := bind_ok_inv h
      obtain ⟨i2, -, h⟩ := bind_ok_inv h
      obtain ⟨t1, ht1, h⟩ := bind_ok_inv h
      obtain ⟨rto, -, h⟩ := bind_ok_inv h
      obtain ⟨i4, -, h⟩ := bind_ok_inv h
      have hc' := ok_inj h
      have hres : t1 = conn.Resend.No ∨ (t1 = conn.Resend.First ∧
          c.incarnation.send.una ≠ c.incarnation.send.iss ∧ c.incarnation.send.window = 0#u64) := by
        split at ht1
        · rename_i hcz
          obtain rfl := ok_inj ht1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcz
          exact Or.inr ⟨rfl, hcz.1.1, hcz.1.2⟩
        · obtain rfl := ok_inj ht1
          exact Or.inl rfl
      have hnext_eq : next' = (if c.incarnation.send.una = c.incarnation.send.iss then c.incarnation.send.iss else c.incarnation.send.una) := by
        rw [hm] at hnext'
        dsimp only at hnext'
        by_cases hs : c.incarnation.send.una = c.incarnation.send.iss <;> simp [hs] at hnext' ⊢ <;> exact hnext'.symm
      rw [← hc', hm, ← he']
      refine Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl, hres, hnext_eq, ?_⟩⟩)
      intro hnot_zwp hecn_on
      have hzwp_f : ¬ (decide ¬(c.incarnation.send.una = c.incarnation.send.iss) && decide (c.incarnation.send.window = 0#u64)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact hnot_zwp
      have hzwp_g : ¬ (decide ¬(c.incarnation.send.una = c.incarnation.send.iss) &&
          decide (c.incarnation.send.window = 0#u64) && decide ¬(beyond = true)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hzwp_f ⊢
        exact fun h => hzwp_f h.1
      simp only [hzwp_g, ↓reduceIte] at hcong
      obtain ⟨⟨e1, b4⟩, hecn, hcong⟩ := bind_ok_inv hcong
      rw [hecn_on] at hecn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hecn)
      obtain ⟨b5, hcw, hcong⟩ := bind_ok_inv hcong
      simp only [↓reduceIte] at hcw
      obtain rfl := ok_inj hcw
      obtain ⟨_, -, hcong⟩ := bind_ok_inv hcong
      obtain ⟨⟨_, _⟩, -, hcong⟩ := bind_ok_inv hcong
      obtain ⟨_, -, hcong⟩ := bind_ok_inv hcong
      have hpair := ok_inj hcong
      simp only [Prod.mk.injEq] at hpair
      exact ⟨hpair.2.2.1.symm, rfl⟩

/-- RFC 3168 §§6.1.1–6.1.2: `output.Conn.outgoing` sets ECN header bits on
outgoing segments:
* Active SYN (`syn = true`, `ack = false`) with `ecn.enabled = .On`: sets both
  `ECE` and `CWR` (RFC 3168 §6.1.1 ECN-setup SYN).
* Passive SYN-ACK (`syn = true`, `ack = true`, `cwr = false`) with
  `agreed.ecn = .On`: sets `ECE` and keeps `CWR = false` (RFC 3168 §6.1.1
  ECN-setup SYN-ACK).
* Established ACK (`syn = false`, `ack = true`) with `agreed.ecn = .On` and
  `ecn.ece_owed = true`: sets `ECE` (RFC 3168 §6.1.3).
* Established fresh data (`syn = false`, `text > 0`, `seq ≥ send.max`,
  `send.window > 0`) with `agreed.ecn = .On` and `ecn.cwr_owed = true`: sets
  `CWR` (RFC 3168 §6.1.2). -/
theorem ecn_syn_flags_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (out : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok out) :
    ((TcpProtoSpec.Flags.ofNat pl.flags.val).syn = true →
      (TcpProtoSpec.Flags.ofNat pl.flags.val).ack = false →
      c.incarnation.ecn.enabled = conn.Ecn.On →
      (TcpProtoSpec.Flags.ofNat out.flags.val).syn = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).ack = false ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).ece = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).cwr = true) ∧
    ((TcpProtoSpec.Flags.ofNat pl.flags.val).syn = true →
      (TcpProtoSpec.Flags.ofNat pl.flags.val).ack = true →
      (TcpProtoSpec.Flags.ofNat pl.flags.val).cwr = false →
      c.incarnation.agreed.ecn = conn.Ecn.On →
      (TcpProtoSpec.Flags.ofNat out.flags.val).syn = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).ack = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).ece = true ∧
      (TcpProtoSpec.Flags.ofNat out.flags.val).cwr = false) ∧
    ((TcpProtoSpec.Flags.ofNat pl.flags.val).syn = false →
      (TcpProtoSpec.Flags.ofNat pl.flags.val).ack = true →
      c.incarnation.agreed.ecn = conn.Ecn.On →
      c.incarnation.ecn.ece_owed = true →
      (TcpProtoSpec.Flags.ofNat out.flags.val).ece = true) ∧
    ((TcpProtoSpec.Flags.ofNat pl.flags.val).syn = false →
      c.incarnation.agreed.ecn = conn.Ecn.On →
      c.incarnation.ecn.cwr_owed = true →
      0 < pl.text.val →
      c.incarnation.send.max.val < min (UScalar.max .U64) (pl.seq.val + pl.text.val) →
      0 < c.incarnation.send.window.val →
      (TcpProtoSpec.Flags.ofNat out.flags.val).cwr = true) := by
  unfold output.Conn.outgoing at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨self1, ack⟩, hself1, h⟩ := bind_ok_inv h
  have hself1_eq : self1 = c := by
    split at hself1
    · obtain ⟨_, _, hself1⟩ := bind_ok_inv hself1
      exact (Prod.mk.inj (ok_inj hself1)).1.symm
    · exact (Prod.mk.inj (ok_inj hself1)).1.symm
  subst self1
  obtain ⟨⟨e, ecn_on⟩, hecn_on, h⟩ := bind_ok_inv h
  obtain ⟨⟨e1, ecn_en⟩, hecn_en, h⟩ := bind_ok_inv h
  have hecn_on_eq : ecn_on = true ↔ c.incarnation.agreed.ecn = conn.Ecn.On := by
    cases hc : c.incarnation.agreed.ecn <;> rw [hc] at hecn_on
    · have := (Prod.mk.inj (ok_inj hecn_on)).2; subst this; simp
    · have := (Prod.mk.inj (ok_inj hecn_on)).2; subst this; simp
  have hecn_en_eq : ecn_en = true ↔ c.incarnation.ecn.enabled = conn.Ecn.On := by
    cases hc : c.incarnation.ecn.enabled <;> rw [hc] at hecn_en
    · have := (Prod.mk.inj (ok_inj hecn_en)).2; subst this; simp
    · have := (Prod.mk.inj (ok_inj hecn_en)).2; subst this; simp
  obtain ⟨⟨s, flags⟩, hflags, h⟩ := bind_ok_inv h
  obtain ⟨⟨flags1, urgent⟩, hurg, h⟩ := bind_ok_inv h
  obtain ⟨seqw, -, h⟩ := bind_ok_inv h
  obtain ⟨opts, -, h⟩ := bind_ok_inv h
  have hout := ok_inj h
  have hout_flags : out.flags = flags1 := by rw [← hout]
  have hurg_bits :
      flags1.val.testBit 1 = flags.val.testBit 1 ∧
      flags1.val.testBit 4 = flags.val.testBit 4 ∧
      flags1.val.testBit 6 = flags.val.testBit 6 ∧
      flags1.val.testBit 7 = flags.val.testBit 7 := by
    split at hurg
    · obtain ⟨_, _, hurg⟩ := bind_ok_inv hurg
      obtain ⟨_, _, hurg⟩ := bind_ok_inv hurg
      have hfl := (Prod.mk.inj (ok_inj hurg)).1
      rw [← hfl]
      exact urg_preserves_ecn_syn_ack flags
    · have hfl := (Prod.mk.inj (ok_inj hurg)).1
      rw [← hfl]
      exact ⟨rfl, rfl, rfl, rfl⟩
  have hsyn_b : (pl.flags &&& arrive.SYN != 0#u8) = pl.flags.val.testBit 1 :=
    u8_and_bit_ne_zero pl.flags arrive.SYN 1 (by simp [arrive.SYN_eq])
  have hack_b : (pl.flags &&& arrive.ACK != 0#u8) = pl.flags.val.testBit 4 :=
    u8_and_bit_ne_zero pl.flags arrive.ACK 4 (by simp [arrive.ACK_eq])
  have hack0_b : decide (pl.flags &&& arrive.ACK = 0#u8) = !pl.flags.val.testBit 4 :=
    u8_and_bit_eq_zero pl.flags arrive.ACK 4 (by simp [arrive.ACK_eq])
  simp only [flags_ofNat_syn, flags_ofNat_ack, flags_ofNat_ece, flags_ofNat_cwr,
             hout_flags, hurg_bits.1, hurg_bits.2.1, hurg_bits.2.2.1, hurg_bits.2.2.2]
  have hece_bits :
      arrive.ECE.val.testBit 1 = false ∧ arrive.ECE.val.testBit 4 = false ∧
      arrive.ECE.val.testBit 6 = true ∧ arrive.ECE.val.testBit 7 = false := by
    simp [arrive.ECE_eq]; decide
  have hcwr_bits :
      arrive.CWR.val.testBit 1 = false ∧ arrive.CWR.val.testBit 4 = false ∧
      arrive.CWR.val.testBit 6 = false ∧ arrive.CWR.val.testBit 7 = true := by
    simp [arrive.CWR_eq]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Active SYN with ECN enabled -> ECE | CWR
    intro hsyn hack hen
    have hsyn' : (pl.flags &&& arrive.SYN != 0#u8) = true := by rw [hsyn_b, hsyn]
    have hack0 : (pl.flags &&& arrive.ACK = 0#u8) := by
      have : decide (pl.flags &&& arrive.ACK = 0#u8) = true := by rw [hack0_b, hack]; rfl
      exact of_decide_eq_true this
    have hen' : ecn_en = true := hecn_en_eq.mpr hen
    simp only [hsyn', ↓reduceIte, lift, bind_ok, hack0, decide_true, hen', Bool.and_self] at hflags
    have hfl := (Prod.mk.inj (ok_inj hflags)).2
    rw [← hfl]
    simp only [testBit_or_u8, hsyn, hack, hece_bits, hcwr_bits, Bool.or_false, Bool.or_true,
               Bool.false_or, and_self]
  · -- Passive SYN-ACK with agreed.ecn = On -> ECE (and CWR unchanged = false)
    intro hsyn hack hcwr hon
    have hsyn' : (pl.flags &&& arrive.SYN != 0#u8) = true := by rw [hsyn_b, hsyn]
    have hack' : (pl.flags &&& arrive.ACK != 0#u8) = true := by rw [hack_b, hack]
    have hack_ne : ¬ (pl.flags &&& arrive.ACK = 0#u8) := by
      intro h0
      have : decide (pl.flags &&& arrive.ACK = 0#u8) = true := decide_eq_true h0
      rw [hack0_b, hack] at this; cases this
    have hon' : ecn_on = true := hecn_on_eq.mpr hon
    simp only [hsyn', ↓reduceIte, lift, bind_ok, hack_ne, decide_false, Bool.false_and,
               Bool.false_eq_true, hack', hon', Bool.and_self] at hflags
    have hfl := (Prod.mk.inj (ok_inj hflags)).2
    rw [← hfl]
    simp only [testBit_or_u8, hsyn, hack, hcwr, hece_bits, Bool.or_false, Bool.or_true, and_self]
  · -- Non-SYN ACK with agreed.ecn = On and ece_owed = true -> ECE
    intro hsyn hack hon hece
    have hsyn' : (pl.flags &&& arrive.SYN != 0#u8) = false := by rw [hsyn_b, hsyn]
    have hack' : (pl.flags &&& arrive.ACK != 0#u8) = true := by rw [hack_b, hack]
    have hon' : ecn_on = true := hecn_on_eq.mpr hon
    simp only [hsyn', Bool.false_eq_true, ↓reduceIte, hon', lift, bind_ok, hece, hack',
               Bool.and_self] at hflags
    obtain ⟨f_out, hf_out, hflags⟩ := bind_ok_inv hflags
    have hfl := (Prod.mk.inj (ok_inj hflags)).2
    rw [← hfl]
    split at hf_out
    · have hf := ok_inj hf_out
      rw [← hf]
      simp only [testBit_or_u8, hece_bits, hcwr_bits, Bool.or_true, Bool.or_false]
    · have hf := ok_inj hf_out
      rw [← hf]
      simp only [testBit_or_u8, hece_bits, Bool.or_true]
  · -- Non-SYN segment with new data (`seq + text > send.max`) and cwr_owed = true -> CWR
    intro hsyn hon hcwr htext hseq hwin
    have hsyn' : (pl.flags &&& arrive.SYN != 0#u8) = false := by rw [hsyn_b, hsyn]
    have hon' : ecn_on = true := hecn_on_eq.mpr hon
    simp only [hsyn', Bool.false_eq_true, ↓reduceIte, hon', lift, bind_ok] at hflags
    obtain ⟨flags_mid, _, hflags⟩ := bind_ok_inv hflags
    have hsat : (core.num.U64.saturating_add pl.seq pl.text) > c.incarnation.send.max := by
      show c.incarnation.send.max.val < (core.num.U64.saturating_add pl.seq pl.text).val
      rw [core.num.U64.saturating_add_val_eq]
      exact hseq
    have hcwr_cond :
        (((c.incarnation.ecn.cwr_owed && (pl.text > 0#u64)) &&
            (core.num.U64.saturating_add pl.seq pl.text > c.incarnation.send.max)) &&
          (c.incarnation.send.window > 0#u64)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hcwr, htext⟩, hsat⟩, hwin⟩
    simp only [hcwr_cond, ↓reduceIte, bind_ok] at hflags
    have hfl := (Prod.mk.inj (ok_inj hflags)).2
    rw [← hfl]
    simp only [testBit_or_u8, hcwr_bits, Bool.or_true]

/-! ## 10. Bonus: `options_sack_rfc` (RFC 2018 §§2, 4) and `arrive_open_with_ce_ece_rfc` (RFC 3168 §6.1.3) -/

/-- RFC 2018 §§2, 4: `output.Conn.options` sets `Sack-Permitted` on active SYN
and on SYN-ACK when SACK was agreed, and on established ACKs with held early
runs when SACK was agreed emits SACK blocks bounded by 3 (with Timestamps) or 4
(without Timestamps) with the triggering block first. The rows are read
through the storage, whose law is `lw`. -/
theorem options_sack_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (flags : U8) (opts : fictionet_proto_tcp.segment.Summary)
    (h : output.Conn.options iR iM eR eM c flags false = ok opts) :
    ((TcpProtoSpec.Flags.ofNat flags.val).syn = true →
      (opts.sack_permitted = fictionet_proto_tcp.segment.Permitted.Yes ↔
        ((TcpProtoSpec.Flags.ofNat flags.val).ack = false ∨ c.incarnation.agreed.sack = conn.Sack.On))) ∧
    ((TcpProtoSpec.Flags.ofNat flags.val).syn = false →
      (TcpProtoSpec.Flags.ofNat flags.val).ack = true →
      c.incarnation.agreed.sack = conn.Sack.On →
      0 < c.early.len.val →
      12 ≤ c.incarnation.agreed.send_mss.val →
      1 ≤ opts.sack_len.val ∧
      opts.sack_len.val ≤
        (match c.incarnation.agreed.stamps with | conn.Stamps.On => 3 | conn.Stamps.Off => 4) ∧
      opts.sack_len.val ≤ c.early.len.val ∧
      ∃ blk, opts.sack.val[0]? = some blk ∧
        blk.left.val =
          (row⟦(lw.view c.early.rows).val,
            if c.incarnation.recv_cold.early_last.val < c.early.len.val
            then c.incarnation.recv_cold.early_last.val else 0⟧.start).val % 4294967296 ∧
        blk.right.val =
          (row⟦(lw.view c.early.rows).val,
            if c.incarnation.recv_cold.early_last.val < c.early.len.val
            then c.incarnation.recv_cold.early_last.val else 0⟧.end).val % 4294967296) := by
  unfold output.Conn.options at h
  obtain ⟨opts0, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s_st, stamps_on⟩, hst, h⟩ := bind_ok_inv h
  have hst_eq : s_st = c.incarnation.agreed.stamps ∧ (stamps_on = true ↔ c.incarnation.agreed.stamps = conn.Stamps.On) := by
    cases hc : c.incarnation.agreed.stamps <;> rw [hc] at hst
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst); simp
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst); simp
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨opts1, -, h⟩ := bind_ok_inv h
  have hsyn_b : (flags &&& arrive.SYN != 0#u8) = flags.val.testBit 1 :=
    u8_and_bit_ne_zero flags arrive.SYN 1 (by simp [arrive.SYN_eq])
  have hack_b : (flags &&& arrive.ACK != 0#u8) = flags.val.testBit 4 :=
    u8_and_bit_ne_zero flags arrive.ACK 4 (by simp [arrive.ACK_eq])
  have hack0_b : decide (flags &&& arrive.ACK = 0#u8) = !flags.val.testBit 4 :=
    u8_and_bit_eq_zero flags arrive.ACK 4 (by simp [arrive.ACK_eq])
  simp only [flags_ofNat_syn, flags_ofNat_ack]
  constructor
  · intro hsyn
    have hsyn' : (flags &&& arrive.SYN != 0#u8) = true := by rw [hsyn_b, hsyn]
    simp only [hsyn', ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨sack_on, hsack, h⟩ := bind_ok_inv h
    have hsack_iff : sack_on = true ↔ c.incarnation.agreed.sack = conn.Sack.On := by
      cases hc : c.incarnation.agreed.sack <;> rw [hc] at hsack
      · have := ok_inj hsack; subst this; simp
      · have := ok_inj hsack; subst this; simp
    have hcond_iff :
        ((true && decide (flags &&& arrive.ACK = 0#u8)) || sack_on) = true ↔
        (flags.val.testBit 4 = false ∨ c.incarnation.agreed.sack = conn.Sack.On) := by
      rw [Bool.true_and, hack0_b, Bool.or_eq_true, hsack_iff]
      cases flags.val.testBit 4 <;> simp
    split at h
    · rename_i hyes
      have hopts := ok_inj h
      rw [← hopts]
      exact ⟨fun _ => hcond_iff.mp hyes, fun _ => rfl⟩
    · rename_i hno
      have hopts := ok_inj h
      rw [← hopts]
      refine ⟨(fun heq => by cases heq), fun hor => absurd (hcond_iff.mpr hor) hno⟩
  · intro hsyn hack hsack_on hlen_pos hmss
    have hsyn' : (flags &&& arrive.SYN != 0#u8) = false := by rw [hsyn_b, hsyn]
    have hack' : (flags &&& arrive.ACK != 0#u8) = true := by rw [hack_b, hack]
    simp only [hsyn', Bool.false_eq_true, ↓reduceIte] at h
    have hcond : ((flags &&& arrive.ACK != 0#u8) &&
        decide (c.early.len > 0#usize)) = true := by
      simp only [hack', Bool.true_and, decide_eq_true_eq]
      exact hlen_pos
    change (if ((flags &&& arrive.ACK != 0#u8) &&
        decide (c.early.len > 0#usize)) = true then _ else _) = ok opts at h
    rw [hcond] at h
    simp only [↓reduceIte] at h
    obtain ⟨cap, hcap, h⟩ := bind_ok_inv h
    have hcap_bounds : 1 ≤ cap.val ∧ cap.val ≤
        min c.early.len.val
          (match c.incarnation.agreed.stamps with | conn.Stamps.On => 3 | conn.Stamps.Off => 4) := by
      have hne0 : c.early.len ≠ 0#usize := by
        intro h0; rw [h0] at hlen_pos; simp at hlen_pos
      unfold output.Conn.sack_blocks_cap at hcap
      simp only [hsack_on, hst_eq.1, hne0, bind_ok, decide_false, not_true_eq_false,
        Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcap
      cases hc : c.incarnation.agreed.stamps
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, bind_ok] at hcap ⊢
        obtain ⟨raw, hraw, hcap⟩ := bind_ok_inv hcap
        have hraw_eq : raw.val = min c.early.len.val 4 := by
          split at hraw
          · rename_i hlt; obtain rfl := ok_inj hraw
            have hltv : c.early.len.val < 4 := hlt; omega
          · rename_i hge; obtain rfl := ok_inj hraw
            have hgev : ¬ (c.early.len.val < 4) := hge; change 4 = min _ 4; omega
        have hge12 : c.incarnation.agreed.send_mss ≥ 12#u64 := hmss
        simp only [hge12, ↓reduceIte] at hcap
        obtain ⟨fit, hfit, hcap⟩ := bind_ok_inv hcap
        obtain ⟨sub, hsub, hfit⟩ := bind_ok_inv hfit
        have hsubv : sub.val = c.incarnation.agreed.send_mss.val - 4 := (sub_ok c.incarnation.agreed.send_mss 4#u64 sub hsub).2
        have hfitv : fit.val = sub.val / 8 := (div_ok sub 8#u64 fit hfit).2
        simp only [lift, bind_ok] at hcap
        split at hcap
        · rename_i hlt; obtain rfl := ok_inj hcap; omega
        · rename_i hge; obtain rfl := ok_inj hcap
          have hgev : ¬ ((UScalar.cast .U64 raw).val < fit.val) := hge
          have hrc : (UScalar.cast .U64 raw).val = raw.val := by
            rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by omega)
          have hfc : (UScalar.cast .Usize fit).val = fit.val := by
            rw [UScalar.cast_val_eq]; have hrb := raw.hBounds; simp only [UScalar.size, UScalarTy.numBits] at hrb ⊢; exact Nat.mod_eq_of_lt (by omega)
          rw [hfc]; omega
      · simp only [hc, ↓reduceIte, bind_ok] at hcap ⊢
        obtain ⟨raw, hraw, hcap⟩ := bind_ok_inv hcap
        have hraw_eq : raw.val = min c.early.len.val 3 := by
          split at hraw
          · rename_i hlt; obtain rfl := ok_inj hraw
            have hltv : c.early.len.val < 3 := hlt; omega
          · rename_i hge; obtain rfl := ok_inj hraw
            have hgev : ¬ (c.early.len.val < 3) := hge; change 3 = min _ 3; omega
        obtain ⟨fit, hfit, hcap⟩ := bind_ok_inv hcap
        have hfitv : fit.val = c.incarnation.agreed.send_mss.val / 8 := (div_ok c.incarnation.agreed.send_mss 8#u64 fit hfit).2
        simp only [lift, bind_ok] at hcap
        split at hcap
        · rename_i hlt; obtain rfl := ok_inj hcap; omega
        · rename_i hge; obtain rfl := ok_inj hcap
          have hgev : ¬ ((UScalar.cast .U64 raw).val < fit.val) := hge
          have hrc : (UScalar.cast .U64 raw).val = raw.val := by
            rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by omega)
          have hfc : (UScalar.cast .Usize fit).val = fit.val := by
            rw [UScalar.cast_val_eq]; have hrb := raw.hBounds; simp only [UScalar.size, UScalarTy.numBits] at hrb ⊢; exact Nat.mod_eq_of_lt (by omega)
          rw [hfc]; omega
    have hcap_pos : 0 < cap.val := by omega
    have hcap_le4 : cap.val ≤ 4 := by cases hc : c.incarnation.agreed.stamps <;> simp only [hc] at hcap_bounds <;> omega
    have hcap_gt0 : cap > 0#usize := hcap_pos
    simp only [hcap_gt0, ↓reduceIte] at h
    obtain ⟨hb1, hb2, hb3, -⟩ := fill_sack_rfc iR iM eR eM lw _ opts1 opts cap hcap_pos hcap_le4 h
    dsimp only at hb1 hb2 hb3
    obtain ⟨hge1, hblk⟩ := hb3 hlen_pos
    exact ⟨hge1, by cases hc : c.incarnation.agreed.stamps <;> simp only [hc] at hcap_bounds ⊢ <;> omega, hb2, hblk⟩

end TcpLayerSackEcn
