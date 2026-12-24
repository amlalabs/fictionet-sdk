import FictionetLayerTcp
import Library
import RttProofs
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutOk
import TcpLayer.Lemmas.Timers.Retransmit.RtoReads
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.RunsClear

/-! # A retransmission timeout before R2

`retransmit_timeout_backoff` reads `Conn::retransmit_timeout` through
`retransmit_timeout_effect` on a row whose R2 is not due: with nothing
outstanding the RTO backs off for the first segment still waiting
(`WaitingBackoff`); with data outstanding the row retransmits, and the lemma
names each field the retransmission writes. Either way the RTT estimate is
kept.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerScoreboard (ok_of_spec)
open TcpLayerTopTimersTickRow
open TcpLayerRetransmitTimeout (retransmitCancelled)

set_option autoImplicit false

namespace TcpLayerTopTimersTickRto

/-- A listener's half-open connection with idle timers on rearms them after
resending its SYN,ACK (`output.rs::retransmit_timeout`). -/
def halfOpenArmed {B E : Type} (row : conn.Conn B E) : conn.Conn B E :=
  if TcpEffect.halfOpenPassive row && TcpLayerIdleOn.idleOn row then TcpEffect.armed row else row

open Classical in
theorem retransmit_timeout_backoff {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hmss : row.congestion.mss.val ≤ 65535)
    (hcfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config row.rtt_config).Valid)
    (hbounded : (RttProofs.tcp row.rtt).Bounded)
    (hrto_lo : 1000 ≤ row.rtt.rto.val) (hrto_hi : row.rtt.rto.val ≤ 60000)
    (h2 : ¬ (
      let syn : Bool := decide (row.send.una = row.send.iss)
      let zwp : Bool := !syn && (row.send.window == 0#u64)
      let zwpAnswered : Prop :=
        row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
      let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
      let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
      since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAnswered)) :
    let syn : Bool := decide (row.send.una = row.send.iss)
    let zwp : Bool := !syn && (row.send.window == 0#u64)
    let beyond : Bool := TcpLayerTier1.flightBeyondProbe row.incarnation
    let zwpAnswered : Prop :=
      row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
    let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
    let r1Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧ ¬ zwpAnswered
    let rowR1 : conn.Conn B E :=
      if r1Hit then
        { clearLimitedTransmit (retransmitCancelled row) with
          incarnation.cold_mask := if row.retrans.r1_advised then (clearLimitedTransmit (retransmitCancelled row)).incarnation.cold_mask
            else (clearLimitedTransmit (retransmitCancelled row)).incarnation.cold_mask ||| conn.COLD_RX,
          incarnation.retrans := { row.retrans with
            retransmissions := rtoExpiryCount row
            r1_advised := true
            negative_advice_owed := true },
          reports :=
            match row.retrans.r1_advised, row.settings.reports with
            | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
            | _, _ => row.reports }
      else { clearLimitedTransmit (retransmitCancelled row) with incarnation.retrans := { row.retrans with retransmissions := rtoExpiryCount row } }
    ∃ row',
      output.Conn.retransmit_timeout bR bM eR eM row now = ok row' ∧
      ((row.send.max = row.send.una ∧ WaitingBackoff bR bM eR eM rowR1 row' now) ∨
       (row.send.max ≠ row.send.una ∧
        ∃ (c' : congestion.Congestion) (cb' : congestion.Cubic) (rtt' : fictionet_core.rtt.Tcp) (mask : U8)
        (cwr_owed' : Bool) (red_until' pls' ple' next' : U64) (resend' : conn.Resend) (retrans' : U64),
        (mask.val &&& conn.COLD_DEFERRED.val) = (if TcpEffect.rearms row then 0 else row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (mask.val &&& conn.COLD_IW.val) = (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) ∧
        (RttProofs.tcp rtt').Bounded ∧
        rtt'.rto.val = min 60000 (2 * row.rtt.rto.val) ∧
        1000 ≤ rtt'.rto.val ∧ rtt'.rto.val ≤ 60000 ∧
        rtt'.short_syn_timeout = (row.rtt.short_syn_timeout || syn) ∧
        next' = (if syn then row.send.iss else row.send.una) ∧
        retrans'.val = min (now.val + rtt'.rto.val) seq.FAR.val ∧
        ((row.congestion.recovery = .Fast →
            pls'.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
            ple'.val = min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
          (row.congestion.recovery ≠ .Fast →
            pls' = row.send_cold.prev_loss_start ∧ ple' = row.send_cold.prev_loss_end)) ∧
        (zwp = true →
          (beyond = false →
            c' = { row.congestion with
              duplicate_acks := 0#u64
              recovery := .None
              recover := c'.recover } ∧ c'.recover.val = row.send.max.val - 1 ∧
            cb' = row.cc.cubic ∧
            cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.ecn.reduced_until) ∧
          (beyond = true →
            (row.incarnation.agreed.ecn = .On → cwr_owed' = true ∧ red_until' = row.send.max) ∧
            (row.incarnation.agreed.ecn = .Off → cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.send.max) ∧
            (row.settings.algorithm = .Reno →
              ∃ fl cT, congestion.flight row.send.una row.send.max = ok fl ∧
                fl.val = row.send.max.val - row.send.una.val ∧
                congestion.timeout row.congestion fl row.send.max
                  (row.send.una < row.send_cold.timer_resent_end) = ok cT ∧
                c' = { cT with recovery := .None } ∧ cb' = row.cc.cubic) ∧
            (row.settings.algorithm = .Cubic →
              ∃ fl cT, congestion.flight row.send.una row.send.max = ok fl ∧
                fl.val = row.send.max.val - row.send.una.val ∧
                congestion.cubic_timeout row.congestion row.cc.cubic fl row.send.max
                  (row.send.una < row.send_cold.timer_resent_end) = ok (cT, cb') ∧
                c' = { cT with recovery := .None }))) ∧
        (zwp = false →
          (row.incarnation.agreed.ecn = .On → cwr_owed' = true ∧ red_until' = row.send.max) ∧
          (row.incarnation.agreed.ecn = .Off → cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.send.max) ∧
          (row.settings.algorithm = .Reno →
            ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
              fl.val = row.send.max.val - row.send.una.val ∧
              congestion.timeout row.congestion fl row.send.max
                (row.send.una < row.send_cold.timer_resent_end) = ok c' ∧
              cb' = row.cc.cubic) ∧
          (row.settings.algorithm = .Cubic →
            ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
              fl.val = row.send.max.val - row.send.una.val ∧
              congestion.cubic_timeout row.congestion row.cc.cubic fl row.send.max
                (row.send.una < row.send_cold.timer_resent_end) = ok (c', cb'))) ∧
        (resend' = if (row.send.window = 0#u64) ∧ !syn ∧
            0 < row.send_buffer.len.val - (next'.val - row.send.una.val)
          then conn.Resend.First else conn.Resend.No) ∧
        row' = halfOpenArmed { rowR1 with
          incarnation.cold_mask := mask,
          incarnation.resend := resend',
          incarnation.timers := { rowR1.timers with persist := seq.FAR, retransmit := retrans' },
          incarnation.send := { rowR1.send with next := next' },
          incarnation.congestion := c',
          incarnation.rtt := rtt',
          incarnation.karn := { rowR1.karn with active := false },
          incarnation.ecn := { rowR1.ecn with cwr_owed := cwr_owed', reduced_until := red_until', timer_hold := false },
          incarnation.send_cold := { rowR1.send_cold with
            prev_loss_start := pls', prev_loss_end := ple',
            sack_resent := 0#u64, ep_seg_budget := 0#u64,
            ep_seg_sent := 0#u64, sack_dups := 0#u8 },
          sacked := { rowR1.sacked with len := 0#usize, dropped := 0#u64 },
          incarnation.cc := { rowR1.cc with cubic := cb' } } ∧ ColdMaskSound row')) ∧
      (RttProofs.tcp row'.rtt).estimate = (RttProofs.tcp row.rtt).estimate := by
  intro syn zwp beyond zwpAnswered since r1Hit rowR1
  have hadv : TcpLayerRetransmitTimeout.advised (clearLimitedTransmit (retransmitCancelled row)) = rowR1 := advised_clear (retransmitCancelled row)
  obtain ⟨row', hrun⟩ :=
    TcpLayerRetransmitTimeoutOk.retransmit_timeout_ok bR bM eR eM row now hvalid hbounded hmss
  refine ⟨row', hrun, ?_⟩
  rw [← hadv]
  have cleared := conn.Conn.clear_limited_transmit_eq bR bM eR eM (retransmitCancelled row)
  have notR2 : ∀ {el : U64},
      seq.sub0 now (TcpLayerRetransmitTimeout.since (clearLimitedTransmit (retransmitCancelled row))) = ok el →
        TcpLayerRetransmitTimeout.r2Due (clearLimitedTransmit (retransmitCancelled row)) el = true → False := by
    intro el elapsed due
    obtain ⟨r, hr, hrv⟩ := seq_sub0_spec now (TcpLayerRetransmitTimeout.since (clearLimitedTransmit (retransmitCancelled row)))
    obtain rfl := Library.ok_inj (elapsed.symm.trans hr)
    exact h2 ((r2Due_clear (retransmitCancelled row) now _ hrv).mp due)
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect bR bM eR eM row now row').mp hrun with
  | listen clear elapsed r2 _ _ _
  | close clear elapsed r2 _ _ _ _ _ _ =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    exact (notR2 elapsed r2).elim
  | waitingFirst clear _ _ waiting backoff =>
    -- Nothing outstanding: the RTO backs off for the first segment still waiting.
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    obtain ⟨after, run, waitingBackoff, estimate⟩ := retransmit_rto_waiting bR bM eR eM
      (TcpLayerRetransmitTimeout.advised (clearLimitedTransmit (retransmitCancelled row))) now hcfg hvalid hbounded hrto_lo hrto_hi
    obtain rfl := Library.ok_inj (run.symm.trans backoff)
    exact ⟨Or.inl ⟨waiting, waitingBackoff⟩, estimate⟩
  | @retransmit _ x _ _ st en red un rto sa bey cwr cg cc t clear _ _ outstanding sackedClear marks beyondProbe
      cut refresh expire unsent rtoMs rearm =>
    -- Data outstanding: the row retransmits from SND.UNA.
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    rw [TcpEffect.runs_clear_eq] at sackedClear
    obtain rfl := Library.ok_inj sackedClear
    obtain rfl := Library.ok_inj (beyondProbe.symm.trans (TcpLayerTier1.flight_beyond_probe_ok _))
    have hbeq : TcpLayerTier1.flightBeyondProbe
        (TcpLayerRetransmitTimeout.probed (clearLimitedTransmit (retransmitCancelled row)) st en) = beyond := rfl
    have hzw : TcpLayerRetransmitTimeout.zeroWindow (clearLimitedTransmit (retransmitCancelled row)) = zwp := by
      unfold TcpLayerRetransmitTimeout.zeroWindow
      by_cases h1 : row.send.una = row.send.iss <;> by_cases h2 : row.send.window = 0#u64 <;>
        simp [zwp, syn, h1, h2]
    -- The cold mask the outcome starts from keeps `COLD_DEFERRED` and `COLD_IW`.
    have hdefR1 : ((TcpLayerRetransmitTimeout.coldMask (clearLimitedTransmit (retransmitCancelled row))).val &&&
        conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
      unfold TcpLayerRetransmitTimeout.coldMask
      split
      · exact (or_cold_rx_deferred _).trans (clearLimitedTransmit_deferred row)
      · exact clearLimitedTransmit_deferred row
    have hiwR1 : ((TcpLayerRetransmitTimeout.coldMask (clearLimitedTransmit (retransmitCancelled row))).val &&&
        conn.COLD_IW.val) = (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) := by
      unfold TcpLayerRetransmitTimeout.coldMask
      split
      · refine Eq.trans ?_ (clearLimitedTransmit_iw row)
        have hor : ((clearLimitedTransmit (retransmitCancelled row)).incarnation.cold_mask ||| conn.COLD_RX).val =
            (clearLimitedTransmit (retransmitCancelled row)).incarnation.cold_mask.val ||| conn.COLD_RX.val := rfl
        have hrx : conn.COLD_RX.val = 2 := conn.COLD_RX_val
        have hiw : conn.COLD_IW.val = 8 := conn.COLD_IW_val
        rw [hor, hrx, hiw, Nat.and_or_distrib_right]
        have h28 : (2 &&& 8 : Nat) = 0 := by decide
        rw [h28, Nat.or_zero]
      · exact clearLimitedTransmit_iw row
    -- The calls the run made.
    obtain ⟨r0, hr0, hr0v⟩ := TcpEffect.rto_ms_exists bR bM eR eM
      (TcpLayerRetransmitTimeout.armed (clearLimitedTransmit (retransmitCancelled row)) x t un)
    obtain rfl := Library.ok_inj (rtoMs.symm.trans hr0)
    obtain ⟨u0, hu0, hu0v⟩ := TcpLayerTopTimersTickRto.conn_unsent_spec bR bM eR eM
      (TcpLayerRetransmitTimeout.rewound (clearLimitedTransmit (retransmitCancelled row)) x t)
    obtain rfl := Library.ok_inj (unsent.symm.trans hu0)
    obtain ⟨mask, hmask, hdef⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
      (TcpLayerRetransmitTimeout.cutRow (clearLimitedTransmit (retransmitCancelled row))
        { row.sacked with len := 0#usize, dropped := 0#u64 } st en cg cwr red cc)
    have hiw := TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of bR bM eR eM _ mask hmask
    have hsound := (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM _ _ hmask).2
    have hx := Library.ok_inj (refresh.symm.trans hmask)
    have hxsend : x.incarnation.send = row.send := by subst hx; rfl
    have hxbuf : x.send_buffer = row.send_buffer := by subst hx; rfl
    have hxrtt : x.incarnation.rtt = row.incarnation.rtt := by subst hx; rfl
    have hxcfg : x.incarnation.rtt_config = row.incarnation.rtt_config := by subst hx; rfl
    -- The RTT state backs off.
    obtain ⟨rtt', hexp, hbd, hv, hlo, hhi, hss⟩ :=
      rtt_expire_spec row.rtt_config row.rtt syn hcfg hvalid hbounded hrto_lo hrto_hi
    rw [hxcfg, hxrtt] at expire
    obtain rfl := Library.ok_inj (expire.symm.trans hexp)
    have estimate : (RttProofs.tcp t).estimate = (RttProofs.tcp row.rtt).estimate := by
      obtain ⟨actual, selected, exactState⟩ :=
        ok_of_spec (RttProofs.tcp_expire_spec row.rtt_config row.rtt syn hvalid hbounded)
      rw [hexp] at selected
      have same := Library.ok_inj selected
      subst actual
      rw [exactState]
      rfl
    -- The timer is armed one RTO from now.
    have hms : rto.val = t.rto.val := by
      have h := hr0v
      change rto.val = min t.rto.val seq.FAR.val at h
      have hfar : t.rto.val ≤ seq.FAR.val := by rw [seq.FAR_val]; omega
      omega
    have hretrans : (core.num.U64.saturating_add now rto).val = min (now.val + t.rto.val) seq.FAR.val := by
      rw [u64_sat_add_val, hms]
    -- SND.NXT goes back, and the resend mark.
    let next' : U64 := if syn then row.send.iss else row.send.una
    let resend' : conn.Resend :=
      if (row.send.window = 0#u64) ∧ !syn ∧
          0 < row.send_buffer.len.val - (next'.val - row.send.una.val)
        then conn.Resend.First else conn.Resend.No
    have hnext : TcpLayerRetransmitTimeout.nextFrom (clearLimitedTransmit (retransmitCancelled row)) x = next' := by
      unfold TcpLayerRetransmitTimeout.nextFrom
      rw [hxsend]
      by_cases h : row.send.una = row.send.iss
      · simp [next', syn, h]
      · simp [next', syn, h]
    have hu' : un.val = x.send_buffer.len.val -
        ((TcpLayerRetransmitTimeout.nextFrom (clearLimitedTransmit (retransmitCancelled row)) x).val - x.incarnation.send.una.val) :=
      hu0v
    rw [hnext, hxbuf, hxsend] at hu'
    have hres : TcpLayerRetransmitTimeout.resendOf (clearLimitedTransmit (retransmitCancelled row)) un = resend' := by
      show _ = if (row.send.window = 0#u64) ∧ !syn ∧
          0 < row.send_buffer.len.val - (next'.val - row.send.una.val)
        then conn.Resend.First else conn.Resend.No
      have h0 : (0#u64).val = 0 := rfl
      rw [← hu']
      unfold TcpLayerRetransmitTimeout.resendOf
      rw [hzw]
      by_cases hs : row.send.una = row.send.iss <;> by_cases hw : row.send.window = 0#u64 <;>
        by_cases hp : 0 < un.val <;> simp [zwp, syn, hs, hw, hp, h0]
    -- The loss marks of fast recovery.
    have hprev : (row.congestion.recovery = .Fast →
          st.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
          en.val = min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
        (row.congestion.recovery ≠ .Fast →
          st = row.send_cold.prev_loss_start ∧ en = row.send_cold.prev_loss_end) := by
      cases marks with
      | @fast width recovering span =>
        obtain ⟨w, hw, hwv⟩ := TcpEffect.max64_exists row.send_cold.loss_flight 1#u64
        obtain rfl := Library.ok_inj (span.symm.trans hw)
        exact ⟨fun _ => ⟨by simp [u64_sat_add_val], by simp [u64_sat_add_val, hwv]⟩,
          fun h => absurd recovering h⟩
      | kept notFast =>
        exact ⟨fun h => absurd h notFast, fun _ => ⟨rfl, rfl⟩⟩
    have hcwrOn : row.incarnation.agreed.ecn = .On →
        TcpLayerRetransmitTimeout.cwrOwed (clearLimitedTransmit (retransmitCancelled row)) = true := fun he => by
      simp [TcpLayerRetransmitTimeout.cwrOwed, TcpLayerRetransmitTimeout.ecnOn, he]
    have hcwrOff : row.incarnation.agreed.ecn = .Off →
        TcpLayerRetransmitTimeout.cwrOwed (clearLimitedTransmit (retransmitCancelled row)) = row.ecn.cwr_owed := fun he => by
      simp [TcpLayerRetransmitTimeout.cwrOwed, TcpLayerRetransmitTimeout.ecnOn, he]
    have hcut1 : ∀ g, zwp = true →
        TcpLayerRetransmitTimeout.closedCut (clearLimitedTransmit (retransmitCancelled row)) g = { g with recovery := .None } :=
      fun g hz => by simp only [TcpLayerRetransmitTimeout.closedCut, hzw, hz, ↓reduceIte]
    have hcut0 : ∀ g, zwp = false → TcpLayerRetransmitTimeout.closedCut (clearLimitedTransmit (retransmitCancelled row)) g = g :=
      fun g hz => by simp only [TcpLayerRetransmitTimeout.closedCut, hzw, hz, Bool.false_eq_true, ↓reduceIte]
    -- The mark is taken off where the idle timer is armed again.
    let mask' : U8 := if TcpEffect.rearms row then mask &&& ~~~conn.COLD_DEFERRED else mask
    have hdef' : (mask'.val &&& conn.COLD_DEFERRED.val) =
        (if TcpEffect.rearms row then 0 else row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
      show ((if TcpEffect.rearms row then mask &&& ~~~conn.COLD_DEFERRED else mask).val &&& _) = _
      split
      · exact TcpEffect.cold_clear mask
      · exact hdef.trans hdefR1
    have hiw' : (mask'.val &&& conn.COLD_IW.val) = (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) := by
      refine Eq.trans ?_ (hiw.trans hiwR1)
      show ((if TcpEffect.rearms row then mask &&& ~~~conn.COLD_DEFERRED else mask).val &&& _) = _
      split
      · exact TcpEffect.cold_clear_and mask _ (by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq]; decide)
      · rfl
    have hrearm_eq : row' = halfOpenArmed { TcpLayerRetransmitTimeout.rearmed
        (clearLimitedTransmit (retransmitCancelled row)) x t un now rto with incarnation.cold_mask := mask' } := by
      have same : (TcpEffect.halfOpenPassive (TcpLayerRetransmitTimeout.rearmed
          (clearLimitedTransmit (retransmitCancelled row)) x t un now rto) &&
          TcpLayerIdleOn.idleOn (TcpLayerRetransmitTimeout.rearmed
          (clearLimitedTransmit (retransmitCancelled row)) x t un now rto)) = TcpEffect.rearms row := by
        subst hx; rfl
      have xmask : x.incarnation.cold_mask = mask := by subst hx; rfl
      have here : ∀ m : U8, (TcpEffect.halfOpenPassive { TcpLayerRetransmitTimeout.rearmed
          (clearLimitedTransmit (retransmitCancelled row)) x t un now rto with incarnation.cold_mask := m } &&
          TcpLayerIdleOn.idleOn { TcpLayerRetransmitTimeout.rearmed
          (clearLimitedTransmit (retransmitCancelled row)) x t un now rto with incarnation.cold_mask := m }) =
          TcpEffect.rearms row := fun _ => same
      unfold halfOpenArmed
      rw [here]
      cases rearm with
      | keep stays =>
        rw [same] at stays
        simp only [mask', stays, Bool.false_eq_true, ↓reduceIte, ← xmask]
        rfl
      | arm resumes arm =>
        rw [same] at resumes
        rw [TcpEffect.arm_idle_eq] at arm
        obtain rfl := Library.ok_inj arm
        simp only [mask', resumes, ↓reduceIte, ← xmask]
        rfl
    have hrearm_rtt : row'.rtt = t := by
      rw [hrearm_eq]; unfold halfOpenArmed; split_ifs <;> rfl
    have hrearm_sound : ColdMaskSound (TcpLayerRetransmitTimeout.rearmed
        (clearLimitedTransmit (retransmitCancelled row)) x t un now rto) → ColdMaskSound row' := by
      intro hs
      have hs' : ColdMaskSound { TcpLayerRetransmitTimeout.rearmed
          (clearLimitedTransmit (retransmitCancelled row)) x t un now rto with incarnation.cold_mask := mask' } := by
        have xmask : x.incarnation.cold_mask = mask := by subst hx; rfl
        have tx : (mask'.val &&& conn.COLD_TX.val) = (x.incarnation.cold_mask.val &&& conn.COLD_TX.val) := by
          rw [xmask]
          show ((if TcpEffect.rearms row then mask &&& ~~~conn.COLD_DEFERRED else mask).val &&& _) = _
          split
          · exact TcpEffect.cold_clear_and mask _ (by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_TX_eq]; decide)
          · rfl
        have rx : (mask'.val &&& conn.COLD_RX.val) = (x.incarnation.cold_mask.val &&& conn.COLD_RX.val) := by
          rw [xmask]
          show ((if TcpEffect.rearms row then mask &&& ~~~conn.COLD_DEFERRED else mask).val &&& _) = _
          split
          · exact TcpEffect.cold_clear_and mask _ (by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_RX_eq]; decide)
          · rfl
        refine ⟨fun h => ?_, fun h => ?_⟩
        · change (mask'.val &&& conn.COLD_TX.val) ≠ 0
          rw [tx]
          exact hs.1 h
        · change (mask'.val &&& conn.COLD_RX.val) ≠ 0
          rw [rx]
          exact hs.2 h
      rw [hrearm_eq]; unfold halfOpenArmed
      split_ifs <;> exact hs'
    -- The congestion cut.
    cases cut with
    | @probe recover probing below =>
      obtain ⟨hz, hb⟩ : zwp = true ∧ beyond = false := by
        unfold TcpLayerRetransmitTimeout.probeOnly at probing
        rw [hzw, hbeq] at probing
        simpa using probing
      obtain ⟨r, hr, hrv⟩ := seq_sub0_spec row.send.max 1#u64
      obtain rfl := Library.ok_inj (below.symm.trans hr)
      refine ⟨Or.inr ⟨outstanding,
        { row.incarnation.congestion with
          duplicate_acks := 0#u64, recovery := congestion.Recovery.None, recover := recover },
        row.incarnation.cc.cubic, t, mask', row.incarnation.ecn.cwr_owed, row.incarnation.ecn.reduced_until, st, en, next', resend',
        core.num.U64.saturating_add now rto,
        hdef', hiw', hbd, hv, hlo, hhi, hss, rfl, hretrans, hprev,
        fun _ => ⟨fun _ => ⟨rfl, by simp [hrv], rfl, rfl, rfl⟩,
          fun hb' => absurd (hb.symm.trans hb') Bool.false_ne_true⟩,
        fun hz' => absurd (hz.symm.trans hz') (by decide), rfl, ?_, ?_⟩, (by rw [hrearm_rtt]; exact estimate)⟩
      · rw [hrearm_eq]
        congr 1
        unfold TcpLayerRetransmitTimeout.rearmed
        rw [hnext, hres]
        subst hx
        rfl
      · apply hrearm_sound
        subst hx
        exact hsound
    | @reno fl cg0 probing algorithm flight timeout =>
      obtain ⟨f, hf, hfv⟩ := congestion_flight_spec row.send.una row.send.max
      obtain rfl := Library.ok_inj (flight.symm.trans hf)
      have hnotProbe : ¬ (zwp = true ∧ beyond = false) := fun ⟨hz, hb⟩ => by
        unfold TcpLayerRetransmitTimeout.probeOnly at probing
        rw [hzw, hbeq, hz, hb] at probing
        exact absurd probing (by decide)
      refine ⟨Or.inr ⟨outstanding,
        TcpLayerRetransmitTimeout.closedCut (clearLimitedTransmit (retransmitCancelled row)) cg0,
        row.incarnation.cc.cubic, t, mask', TcpLayerRetransmitTimeout.cwrOwed (clearLimitedTransmit (retransmitCancelled row)),
        row.send.max, st, en, next', resend', core.num.U64.saturating_add now rto,
        hdef', hiw', hbd, hv, hlo, hhi, hss, rfl, hretrans, hprev,
        fun hz => ⟨fun hb => absurd ⟨hz, hb⟩ hnotProbe,
          fun _ => ⟨fun he => ⟨hcwrOn he, rfl⟩, fun he => ⟨hcwrOff he, rfl⟩,
            fun _ => ⟨fl, cg0, flight, hfv, timeout, hcut1 cg0 hz, rfl⟩,
            fun ha => (nomatch algorithm.symm.trans ha)⟩⟩,
        fun hz => ⟨fun he => ⟨hcwrOn he, rfl⟩, fun he => ⟨hcwrOff he, rfl⟩,
          fun _ => ⟨fl, flight, hfv, by rw [hcut0 cg0 hz]; exact timeout, rfl⟩,
          fun ha => (nomatch algorithm.symm.trans ha)⟩,
        rfl, ?_, ?_⟩, (by rw [hrearm_rtt]; exact estimate)⟩
      · rw [hrearm_eq]
        congr 1
        unfold TcpLayerRetransmitTimeout.rearmed
        rw [hnext, hres]
        subst hx
        rfl
      · apply hrearm_sound
        subst hx
        exact hsound
    | @cubic fl cg0 cb probing algorithm flight timeout =>
      obtain ⟨f, hf, hfv⟩ := congestion_flight_spec row.send.una row.send.max
      obtain rfl := Library.ok_inj (flight.symm.trans hf)
      have hnotProbe : ¬ (zwp = true ∧ beyond = false) := fun ⟨hz, hb⟩ => by
        unfold TcpLayerRetransmitTimeout.probeOnly at probing
        rw [hzw, hbeq, hz, hb] at probing
        exact absurd probing (by decide)
      refine ⟨Or.inr ⟨outstanding,
        TcpLayerRetransmitTimeout.closedCut (clearLimitedTransmit (retransmitCancelled row)) cg0,
        cb, t, mask', TcpLayerRetransmitTimeout.cwrOwed (clearLimitedTransmit (retransmitCancelled row)),
        row.send.max, st, en, next', resend', core.num.U64.saturating_add now rto,
        hdef', hiw', hbd, hv, hlo, hhi, hss, rfl, hretrans, hprev,
        fun hz => ⟨fun hb => absurd ⟨hz, hb⟩ hnotProbe,
          fun _ => ⟨fun he => ⟨hcwrOn he, rfl⟩, fun he => ⟨hcwrOff he, rfl⟩,
            fun ha => (nomatch algorithm.symm.trans ha),
            fun _ => ⟨fl, cg0, flight, hfv, timeout, hcut1 cg0 hz⟩⟩⟩,
        fun hz => ⟨fun he => ⟨hcwrOn he, rfl⟩, fun he => ⟨hcwrOff he, rfl⟩,
          fun ha => (nomatch algorithm.symm.trans ha),
          fun _ => ⟨fl, flight, hfv, by rw [hcut0 cg0 hz]; exact timeout⟩⟩,
        rfl, ?_, ?_⟩, (by rw [hrearm_rtt]; exact estimate)⟩
      · rw [hrearm_eq]
        congr 1
        unfold TcpLayerRetransmitTimeout.rearmed
        rw [hnext, hres]
        subst hx
        rfl
      · apply hrearm_sound
        subst hx
        exact hsound

end TcpLayerTopTimersTickRto
