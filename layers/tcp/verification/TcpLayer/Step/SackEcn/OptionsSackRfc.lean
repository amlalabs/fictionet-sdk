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
import TcpLayer.Effect.Output.DataMss
import TcpLayer.Effect.Output.DataMssCold
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Output.BackoffWaitingFirst
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Output.Options
import TcpLayer.Effect.Output.SackBlocksCap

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
    cases (TcpEffect.data_mss_effect iR iM eR eM c' dm).mp hdm with
    | hot _ => exact Nat.le_refl _
    | cold _ hcold =>
      cases (TcpEffect.data_mss_cold_effect iR iM eR eM c' dm).mp hcold with
      | no_blocks _ => exact Nat.le_refl _
      | with_blocks _ _ hsub =>
        have := sub0_val hsub; omega
  have goFirst : ∀ out, TcpEffect.PlanFirstRun iR iM eR eM c out → out = some pl →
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
    intro out hrun heq
    match hrun with
    | .probe (mss := d0) (mss_ok := hd0) (probe := hc) .. =>
      obtain rfl := Option.some.inj heq
      -- The zero-window probe: one octet at SND.UNA.
      have hd_le := hdm_bound _ d0 rfl hd0
      unfold TcpEffect.planFirstZeroWinProbe at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨hw, hn⟩, hum'⟩, hnr⟩, _⟩, hdpos⟩ := hc
      have hrec : c.incarnation.congestion.recovery = .None := by
        cases hrc : c.incarnation.congestion.recovery <;>
          rw [hrc] at hnr <;>
          simp [TcpEffect.planFirstNotRecovering] at hnr
      have hd1 : 0 < d0.val := hdpos
      have hum'' : c.incarnation.send.una.val < c.incarnation.send.max.val := hum'
      refine ⟨?_, Nat.le_refl _, ?_, Or.inl ⟨hw, hn, hum'', hrec, rfl, rfl⟩⟩
      · show (1#u64 : U64).val ≤ _
        simp; omega
      · show c.incarnation.send.una.val + (1#u64 : U64).val ≤ _
        simp; omega
    | .dropped .. => cases heq
    | .planned (mss := dm) (rxtClamped := m) (fromSeq := frm) (hStart := hs) (hEnd := he)
        (start := start) (avail := avail) (availMss := text0) (text := text)
        (mss_ok := hdm) (rxt_ok := hm) (from_ok := hfrm) (hole_ok := hhole) (span := hspan)
        (min1_ok := htext0) (min2_ok := htext) (again_ok := hp) .. =>
      obtain rfl := Option.some.inj heq
      have hmv := TcpEffect.min64_val hm
      have hfrmv := TcpEffect.max64_val hfrm
      have hhole' : assemble.first_hole (lw.view c.sacked.rows) c.sacked.len frm c.incarnation.send.max = ok (hs, he) := by
        match (TcpEffect.runs_first_hole_effect _ _ _ _ _ _).mp hhole with
        | .mk (asRef := href) (hole := hf) =>
          rw [lw.as_ref] at href
          obtain rfl := ok_inj href
          exact hf
      obtain ⟨h1, h2, h3, -⟩ :=
        early_first_hole_spec _ c.sacked.len frm c.incarnation.send.max hs he (by omega) hhole'
      have hdm_le : dm.val ≤ c.incarnation.agreed.send_mss.val := hdm_bound _ dm rfl hdm
      have htext0_val := TcpEffect.min64_val htext0
      have htext_val : text.val ≤ min avail.val dm.val := by
        have := TcpEffect.min64_val htext; omega
      have hpl_fields := TcpEffect.plan_again_fields iR iM eR eM hp
      rw [hpl_fields.1, hpl_fields.2]
      match hspan with
      | .hole (holeLen := diff) (has_hole := hcond) (hole_len_ok := hdiff) (avail_ok := hav) .. =>
        unfold TcpEffect.planFirstHasHole at hcond
        have hltv : hs.val < he.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
        have hdiffv := (sub_ok he hs diff hdiff).2
        have havv := TcpEffect.min64_val hav
        refine ⟨by omega, by omega, by omega, Or.inr ?_⟩
        intro _ frm' hs' he' hfrm' hhole'' _
        have hfrm_eq : frm' = frm := UScalar.eq_of_val_eq (by omega)
        subst hfrm_eq
        rw [hhole'] at hhole''
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hhole'')
        exact ⟨rfl, by omega⟩
      | .no_hole (no_hole := hcond) (sent_ok := hi) (avail_ok := hav) .. =>
        have hiv := sub0_val hi
        have havv := TcpEffect.min64_val hav
        refine ⟨by omega, Nat.le_refl _, by omega, Or.inr ?_⟩
        intro hlen_pos frm' hs' he' hfrm' hhole'' hlt'
        have hfrm_eq : frm' = frm := UScalar.eq_of_val_eq (by omega)
        subst hfrm_eq
        rw [hhole'] at hhole''
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hhole'')
        have hboth : TcpEffect.planFirstHasHole c hs he = true := by
          unfold TcpEffect.planFirstHasHole
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hlen_pos, hlt'⟩
        exact absurd hboth (by rw [hcond]; exact Bool.false_ne_true)
  exact goFirst _ ((TcpEffect.plan_first_effect iR iM eR eM c (some pl)).mp h) rfl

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
  have clearFields : ∀ {self1 : conn.Conn B E},
      conn.Conn.clear_limited_transmit iR iM eR eM c = ok self1 →
      self1 = { c with incarnation := { c.incarnation with
        cold_mask := self1.cold_mask, send_cold := self1.send_cold } } := by
    intro self1 clearRun
    rewrite [conn.Conn.clear_limited_transmit_eq] at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun]
  let result (final : conn.Conn B E) : Prop :=
      (c.incarnation.state = conn.State.SynReceived ∧
        (final.incarnation.state = conn.State.TimeWait ∨ final.incarnation.state = conn.State.Listen ∨
          (final.incarnation.state = conn.State.Closed ∧ final.reports.close = conn.CloseReport.Normal))) ∨
      (final.sacked.len = 0#usize ∧
       ((final.incarnation.state = conn.State.Closed ∧ final.reports.close = conn.CloseReport.Aborted) ∨
        (final.incarnation.karn.active = false ∧
         final.incarnation.ecn.timer_hold = false ∧
         (final.incarnation.resend = conn.Resend.No ∨
           (final.incarnation.resend = conn.Resend.First ∧ c.incarnation.send.una ≠ c.incarnation.send.iss ∧
             c.incarnation.send.window = 0#u64)) ∧
         final.incarnation.send.next = (if c.incarnation.send.una = c.incarnation.send.iss then c.incarnation.send.iss else c.incarnation.send.una) ∧
         (¬ (c.incarnation.send.una ≠ c.incarnation.send.iss ∧ c.incarnation.send.window = 0#u64) →
           c.incarnation.agreed.ecn = conn.Ecn.On →
           final.incarnation.ecn.cwr_owed = true ∧ final.incarnation.ecn.reduced_until = c.incarnation.send.max)))) ∨
      (c.incarnation.send.max = c.incarnation.send.una ∧ final.incarnation.state = c.incarnation.state ∧ final.sacked = c.sacked ∧
        final.incarnation.karn = c.incarnation.karn ∧
        final.incarnation.ecn = { c.incarnation.ecn with reduced_until :=
          (TcpLayerTier1.waitingFirstReducedUntil c.send (decide (c.send.una = c.send.iss))) } ∧
        final.incarnation.resend = c.incarnation.resend ∧
        final.incarnation.send = c.incarnation.send ∧
        final.incarnation.congestion = { c.incarnation.congestion with recover := c.incarnation.send.una })
  have goRetrans : ∀ out, TcpEffect.RetransmitTimeoutRun iR iM eR eM c now out → result out := by
    intro out hrun
    match hrun with
    | .restore_time_wait (self1 := self1) (clear_ok := hclr) (syn_recv := hsynr)
        (has_saved := readSaved) (restore_ok := hrtw) .. =>
      dsimp only [result]
      rw [clearFields hclr] at hsynr readSaved hrtw
      dsimp only at hsynr readSaved hrtw
      have hsome : c.reopen.saved.isSome = true := by
        cases hs : c.reopen.saved <;> simp [conn.ReopenState.has_saved_eq, hs] at readSaved ⊢
      obtain ⟨saved, hs⟩ := Option.isSome_iff_exists.mp hsome
      unfold arrive.Conn.restore_time_wait_at at hrtw
      obtain ⟨self1', hrtw_eq, hrtw⟩ := bind_ok_inv hrtw
      unfold arrive.Conn.restore_time_wait at hrtw_eq
      simp only [hs, lift, bind_ok, TcpEffect.ring_clear_eq, TcpEffect.runs_clear_eq] at hrtw_eq
      obtain ⟨_, -, hrtw_eq⟩ := bind_ok_inv hrtw_eq
      obtain ⟨settled, settledRun, hrtw_eq⟩ := bind_ok_inv hrtw_eq
      have hsettled : settled.incarnation.state = .TimeWait := by
        rw [TcpLayerSettleIdle.settle_idle_eq] at settledRun
        rw [← ok_inj settledRun]
      obtain ⟨self1'', hself1'', hrtw_eq⟩ := bind_ok_inv hrtw_eq
      obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM settled self1'' hself1''
      have hs1_eq := ok_inj hrtw_eq
      obtain ⟨b4, -, hrtw⟩ := bind_ok_inv hrtw
      split at hrtw
      · unfold arrive.Conn.close_row at hrtw
        obtain ⟨_, -, hrtw⟩ := bind_ok_inv hrtw
        simp only [lift, bind_ok] at hrtw
        obtain ⟨⟨_, _⟩, -, hrtw⟩ := bind_ok_inv hrtw
        have hc' := ok_inj hrtw
        rw [← hc']
        exact Or.inl ⟨hsynr, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · have hc' := ok_inj hrtw
        rw [← hc', ← hs1_eq, hm]
        exact Or.inl ⟨hsynr, Or.inl hsettled⟩
    | .listen_again (self1 := self1) (clear_ok := hclr) (syn_recv := hsynr) (listen_ok := hlis) .. =>
      dsimp only [result]
      rw [clearFields hclr] at hsynr hlis
      dsimp only at hsynr hlis
      unfold arrive.Conn.listen_again at hlis
      obtain ⟨_, -, hlis⟩ := bind_ok_inv hlis
      obtain ⟨_, -, hlis⟩ := bind_ok_inv hlis
      obtain ⟨_, -, hlis⟩ := bind_ok_inv hlis
      obtain ⟨_, -, hlis⟩ := bind_ok_inv hlis
      simp only [lift, bind_ok] at hlis
      have hc' := ok_inj hlis
      rw [← hc']
      exact Or.inl ⟨hsynr, Or.inr (Or.inl rfl)⟩
    | .abort_close (self1 := self1) (clear_ok := hclr) (clear_sacked := hr5) (close_ok := hcls) .. =>
      dsimp only [result]
      rw [clearFields hclr] at hr5 hcls
      dsimp only at hr5 hcls
      rw [TcpEffect.runs_clear_eq] at hr5
      have hr5' := ok_inj hr5
      unfold arrive.Conn.close_row at hcls
      obtain ⟨_, -, hcls⟩ := bind_ok_inv hcls
      simp only [lift, bind_ok] at hcls
      obtain ⟨⟨_, _⟩, -, hcls⟩ := bind_ok_inv hcls
      have hc' := ok_inj hcls
      rw [← hc', ← hr5']
      exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
    | .backoff_waiting_first (self1 := self1) (clear_ok := hclr) (no_flight := waiting)
        (backoff_ok := hbwf) .. =>
      dsimp only [result]
      rw [clearFields hclr] at waiting hbwf
      dsimp only at waiting hbwf
      let aged := TcpEffect.retransAged { c with incarnation := { c.incarnation with
        cold_mask := self1.cold_mask, send_cold := self1.send_cold } }
      have reducedEq :
          TcpEffect.backoffReducedUntil aged
            (decide (c.incarnation.send.una = c.incarnation.send.iss)) =
            TcpLayerTier1.waitingFirstReducedUntil c.send (decide (c.send.una = c.send.iss)) := by
        unfold TcpEffect.backoffReducedUntil TcpLayerTier1.waitingFirstReducedUntil
        dsimp only [aged, TcpEffect.retransAged, conn.Conn.send]
        by_cases syn : c.incarnation.send.una = c.incarnation.send.iss <;>
          by_cases maxEq : c.incarnation.send.max = c.incarnation.send.iss <;> simp [syn, maxEq]
      have goBwf : ∀ final, TcpEffect.BackoffWaitingFirstRun iR iM eR eM aged now
          (decide (c.incarnation.send.una = c.incarnation.send.iss)) final →
          final.incarnation.state = c.incarnation.state ∧ final.sacked = c.sacked ∧
          final.incarnation.karn = c.incarnation.karn ∧
          final.incarnation.ecn = { c.incarnation.ecn with reduced_until :=
            (TcpLayerTier1.waitingFirstReducedUntil c.send (decide (c.send.una = c.send.iss))) } ∧
          final.incarnation.resend = c.incarnation.resend ∧
          final.incarnation.send = c.incarnation.send ∧
          final.incarnation.congestion = { c.incarnation.congestion with recover := c.incarnation.send.una } := by
        intro final run
        match run with
        | .idle_off .. =>
          simp only [TcpEffect.backoffArmed, reducedEq]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | .idle_quiet (arm1_ok := h1) .. =>
          obtain ⟨_, _, _, u1⟩ := TcpLayerTier1.arm_idle_update iR iM eR eM _ _ h1
          rw [u1]
          simp only [TcpEffect.backoffArmed, reducedEq]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | .idle_keep_alive (arm1_ok := h1) (ka_ok := h2) (arm2_ok := h3) .. =>
          obtain ⟨_, _, _, u1⟩ := TcpLayerTier1.arm_idle_update iR iM eR eM _ _ h1
          obtain ⟨_, _, _, _, u2⟩ := TcpLayerTier1.keep_alive_due_update iR iM eR eM _ _ _ h2
          obtain ⟨_, _, _, u3⟩ := TcpLayerTier1.arm_idle_update iR iM eR eM _ _ h3
          rw [u3, u2, u1]
          simp only [TcpEffect.backoffArmed, reducedEq]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact Or.inr (Or.inr ⟨waiting, goBwf _
        ((TcpEffect.backoff_waiting_first_effect iR iM eR eM aged now
          (decide (c.incarnation.send.una = c.incarnation.send.iss)) _).mp hbwf)⟩)
    | .retransmit (self1 := self1) (self2 := self2) (unsent := unsent) (clear_ok := hclr)
        (clear_sacked := he) (cong_run := hcong) (refresh_ok := hself2) .. =>
      dsimp only [result]
      rw [clearFields hclr] at he hcong hself2 ⊢
      dsimp only at he hcong hself2
      rw [TcpEffect.runs_clear_eq] at he
      have he' := ok_inj he
      obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ hself2
      have hres :
          TcpEffect.retransResend { c with incarnation := { c.incarnation with
              cold_mask := self1.cold_mask, send_cold := self1.send_cold } } unsent = conn.Resend.No ∨
            (TcpEffect.retransResend { c with incarnation := { c.incarnation with
              cold_mask := self1.cold_mask, send_cold := self1.send_cold } } unsent = conn.Resend.First ∧
              c.incarnation.send.una ≠ c.incarnation.send.iss ∧ c.incarnation.send.window = 0#u64) := by
        unfold TcpEffect.retransResend TcpEffect.retransZeroWindow
        by_cases hcz : ((decide (¬ (c.incarnation.send.una = c.incarnation.send.iss)) &&
            decide (c.incarnation.send.window = 0#u64)) && decide (unsent > 0#u64)) = true
        · simp only [hcz, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcz
          obtain ⟨⟨notSyn, zeroWindow⟩, _⟩ := hcz
          exact Or.inr ⟨True.intro, notSyn, zeroWindow⟩
        · simp only [hcz, Bool.false_eq_true, ↓reduceIte]
          exact Or.inl True.intro
      have hnext_eq :
          TcpEffect.retransNextSeq { c with incarnation := { c.incarnation with
              cold_mask := self1.cold_mask, send_cold := self1.send_cold } } self2 =
            (if c.incarnation.send.una = c.incarnation.send.iss then c.incarnation.send.iss
              else c.incarnation.send.una) := by
        unfold TcpEffect.retransNextSeq
        rw [hm]
      rw [hnext_eq, hm, ← he']
      refine Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl, hres, rfl, ?_⟩⟩)
      intro hnot_zwp hecn_on
      match hcong with
      | .zero_window_probe (zero_win := hzw) .. =>
        unfold TcpEffect.retransZeroWindow at hzw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hzw
        exfalso
        exact hnot_zwp hzw
      | .reno .. | .cubic .. =>
        unfold TcpEffect.retransCwrOwed
        rw [hecn_on]
        exact ⟨rfl, rfl⟩
  exact goRetrans _ ((TcpEffect.retransmit_timeout_effect iR iM eR eM c now c').mp h)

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
  have goOut : ∀ out', TcpEffect.OutgoingRun iR iM eR eM c pl win out' → out' = out →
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
    intro out' hrun heq
    match hrun with
    | .mk (flags := outFlags) (urgent_run := hurg) .. =>
      subst heq
      have hecn_on_eq : TcpEffect.outgoingEcnOn c = true ↔ c.incarnation.agreed.ecn = conn.Ecn.On := by
        unfold TcpEffect.outgoingEcnOn
        cases c.incarnation.agreed.ecn <;> simp
      have hecn_en_eq : TcpEffect.outgoingEcnEnabled c = true ↔ c.incarnation.ecn.enabled = conn.Ecn.On := by
        unfold TcpEffect.outgoingEcnEnabled
        cases c.incarnation.ecn.enabled <;> simp
      have hurg_bits :
          outFlags.val.testBit 1 = (TcpEffect.outgoingBaseFlags c pl).val.testBit 1 ∧
          outFlags.val.testBit 4 = (TcpEffect.outgoingBaseFlags c pl).val.testBit 4 ∧
          outFlags.val.testBit 6 = (TcpEffect.outgoingBaseFlags c pl).val.testBit 6 ∧
          outFlags.val.testBit 7 = (TcpEffect.outgoingBaseFlags c pl).val.testBit 7 := by
        cases hurg with
        | off _ => exact ⟨rfl, rfl, rfl, rfl⟩
        | on _ _ _ => exact urg_preserves_ecn_syn_ack (TcpEffect.outgoingBaseFlags c pl)
      have hsyn_b : (pl.flags &&& arrive.SYN != 0#u8) = pl.flags.val.testBit 1 :=
        u8_and_bit_ne_zero pl.flags arrive.SYN 1 (by simp [arrive.SYN_eq])
      have hack_b : (pl.flags &&& arrive.ACK != 0#u8) = pl.flags.val.testBit 4 :=
        u8_and_bit_ne_zero pl.flags arrive.ACK 4 (by simp [arrive.ACK_eq])
      have hack0_b : decide (pl.flags &&& arrive.ACK = 0#u8) = !pl.flags.val.testBit 4 :=
        u8_and_bit_eq_zero pl.flags arrive.ACK 4 (by simp [arrive.ACK_eq])
      simp only [flags_ofNat_syn, flags_ofNat_ack, flags_ofNat_ece, flags_ofNat_cwr,
                 hurg_bits.1, hurg_bits.2.1, hurg_bits.2.2.1, hurg_bits.2.2.2]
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
        have hen' : TcpEffect.outgoingEcnEnabled c = true := hecn_en_eq.mpr hen
        unfold TcpEffect.outgoingBaseFlags
        simp only [hsyn', ↓reduceIte, hack0, decide_true, hen', Bool.and_self,
                   testBit_or_u8, hsyn, hack, hece_bits, hcwr_bits, Bool.or_false, Bool.or_true,
                   Bool.false_or, and_self]
      · -- Passive SYN-ACK with agreed.ecn = On -> ECE (and CWR unchanged = false)
        intro hsyn hack hcwr hon
        have hsyn' : (pl.flags &&& arrive.SYN != 0#u8) = true := by rw [hsyn_b, hsyn]
        have hack' : (pl.flags &&& arrive.ACK != 0#u8) = true := by rw [hack_b, hack]
        have hack_ne : ¬ (pl.flags &&& arrive.ACK = 0#u8) := by
          intro h0
          have : decide (pl.flags &&& arrive.ACK = 0#u8) = true := decide_eq_true h0
          rw [hack0_b, hack] at this; cases this
        have hon' : TcpEffect.outgoingEcnOn c = true := hecn_on_eq.mpr hon
        unfold TcpEffect.outgoingBaseFlags
        simp only [hsyn', ↓reduceIte, hack_ne, decide_false, Bool.false_and,
                   Bool.false_eq_true, hack', hon', Bool.and_self,
                   testBit_or_u8, hsyn, hack, hcwr, hece_bits, Bool.or_false, Bool.or_true, and_self]
      · -- Non-SYN ACK with agreed.ecn = On and ece_owed = true -> ECE
        intro hsyn hack hon hece
        have hsyn' : (pl.flags &&& arrive.SYN != 0#u8) = false := by rw [hsyn_b, hsyn]
        have hack' : (pl.flags &&& arrive.ACK != 0#u8) = true := by rw [hack_b, hack]
        have hon' : TcpEffect.outgoingEcnOn c = true := hecn_on_eq.mpr hon
        unfold TcpEffect.outgoingBaseFlags
        simp only [hsyn', Bool.false_eq_true, ↓reduceIte, hon', hece, hack', Bool.and_self]
        split
        · simp only [testBit_or_u8, hece_bits, hcwr_bits, Bool.or_true, Bool.or_false]
        · simp only [testBit_or_u8, hece_bits, Bool.or_true]
      · -- Non-SYN segment with new data (`seq + text > send.max`) and cwr_owed = true -> CWR
        intro hsyn hon hcwr htext hseq hwin
        have hsyn' : (pl.flags &&& arrive.SYN != 0#u8) = false := by rw [hsyn_b, hsyn]
        have hon' : TcpEffect.outgoingEcnOn c = true := hecn_on_eq.mpr hon
        have hsat : (core.num.U64.saturating_add pl.seq pl.text) > c.incarnation.send.max := by
          show c.incarnation.send.max.val < (core.num.U64.saturating_add pl.seq pl.text).val
          rw [core.num.U64.saturating_add_val_eq]
          exact hseq
        have hcwr_cond :
            (((c.incarnation.ecn.cwr_owed && decide (pl.text > 0#u64)) &&
                decide (core.num.U64.saturating_add pl.seq pl.text > c.incarnation.send.max)) &&
              decide (c.incarnation.send.window > 0#u64)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hcwr, htext⟩, hsat⟩, hwin⟩
        unfold TcpEffect.outgoingBaseFlags
        simp only [hsyn', Bool.false_eq_true, ↓reduceIte, hon', hcwr_cond,
                   testBit_or_u8, hcwr_bits, Bool.or_true]
  exact goOut _ ((TcpEffect.outgoing_effect iR iM eR eM c pl win out).mp h) rfl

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
  have hsyn_b : (flags &&& arrive.SYN != 0#u8) = flags.val.testBit 1 :=
    u8_and_bit_ne_zero flags arrive.SYN 1 (by simp [arrive.SYN_eq])
  have hack_b : (flags &&& arrive.ACK != 0#u8) = flags.val.testBit 4 :=
    u8_and_bit_ne_zero flags arrive.ACK 4 (by simp [arrive.ACK_eq])
  have hack0_b : decide (flags &&& arrive.ACK = 0#u8) = !flags.val.testBit 4 :=
    u8_and_bit_eq_zero flags arrive.ACK 4 (by simp [arrive.ACK_eq])
  simp only [flags_ofNat_syn, flags_ofNat_ack]
  have hcap_bounds :
      c.incarnation.agreed.sack = conn.Sack.On →
      0 < c.early.len.val →
      12 ≤ c.incarnation.agreed.send_mss.val →
      1 ≤ (TcpEffect.sackBlocksCapValue c false).val ∧
      (TcpEffect.sackBlocksCapValue c false).val ≤
        min c.early.len.val
          (match c.incarnation.agreed.stamps with | conn.Stamps.On => 3 | conn.Stamps.Off => 4) := by
    intro hsack_on hlen_pos hmss
    have hne0 : c.early.len ≠ 0#usize := by
      intro h0; rw [h0] at hlen_pos; simp at hlen_pos
    rw [TcpEffect.sackBlocksCapValue_val]
    unfold TcpEffect.sackBlocksCapNat
    simp only [hsack_on, hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases hc : c.incarnation.agreed.stamps with
    | On => dsimp only; omega
    | Off => simp only [hmss, ↓reduceIte]; omega
  match (TcpEffect.options_effect iR iM eR eM c flags false opts).mp h with
  | .syn (is_syn := hsyn) .. =>
    constructor
    · intro _
      unfold TcpEffect.optionsSynSackPermitted TcpEffect.optionsSynOnly TcpEffect.optionsSackOn
      rw [hsyn, Bool.true_and, hack0_b]
      cases flags.val.testBit 4 <;> cases c.incarnation.agreed.sack <;> simp
    · intro hsyn_f
      rw [hsyn_b, hsyn_f] at hsyn
      cases hsyn
  | .no_sack (not_syn := hnsyn) (no_sack := hno) .. =>
    constructor
    · intro hsyn_t
      rw [hsyn_b, hsyn_t] at hnsyn
      cases hnsyn
    · intro _ hack _ hlen_pos _
      exfalso
      unfold TcpEffect.optionsTrySack at hno
      have hack' : (flags &&& arrive.ACK != 0#u8) = true := by rw [hack_b, hack]
      have hpos' : decide (c.early.len > 0#usize) = true := decide_eq_true hlen_pos
      simp [hack', hpos'] at hno; omega
  | .sack_zero_cap (not_syn := hnsyn) (cap_ok := hcap) (zero_cap := hzero) .. =>
    constructor
    · intro hsyn_t
      rw [hsyn_b, hsyn_t] at hnsyn
      cases hnsyn
    · intro _ _ hsack_on hlen_pos hmss
      exfalso
      rw [TcpEffect.sack_blocks_cap_eq, Result.ok.injEq] at hcap
      subst hcap
      have hb := hcap_bounds hsack_on hlen_pos hmss
      exact hzero hb.1
  | .sack_filled (base := opts1) (cap := cap) (not_syn := hnsyn) (cap_ok := hcap)
      (pos_cap := hcap_pos) (fill_ok := hfill) .. =>
    constructor
    · intro hsyn_t
      rw [hsyn_b, hsyn_t] at hnsyn
      cases hnsyn
    · intro _ _ hsack_on hlen_pos hmss
      rw [TcpEffect.sack_blocks_cap_eq, Result.ok.injEq] at hcap
      subst hcap
      have hcap_b := hcap_bounds hsack_on hlen_pos hmss
      have hcap_pos' : 0 < (TcpEffect.sackBlocksCapValue c false).val := hcap_pos
      have hcap_le4 : (TcpEffect.sackBlocksCapValue c false).val ≤ 4 :=
        TcpEffect.sackBlocksCapValue_le4 c false
      obtain ⟨hb1, hb2, hb3, -⟩ :=
        fill_sack_rfc iR iM eR eM lw _ opts1 opts _ hcap_pos' hcap_le4 hfill
      obtain ⟨hge1, hblk⟩ := hb3 hlen_pos
      exact ⟨hge1, by cases hc : c.incarnation.agreed.stamps <;> simp only [hc] at hcap_b ⊢ <;> omega,
        hb2, hblk⟩

end TcpLayerSackEcn
