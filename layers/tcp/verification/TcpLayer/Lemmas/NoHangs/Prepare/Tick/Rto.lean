import TcpLayer.Lemmas.NoHangs.Prepare.Tick.RtoBackoff
import TcpLayer.Lemmas.NoHangs.Prepare.Tick.RtoRetransmit

/-! # A retransmission timeout does not raise a row's weight

`retransmit_timeout_weight`: `retransmit_timeout` at `now` on a row whose
retransmission timer is reached at `now` leaves its weight at `now` no
higher.

* R2 reached: the row closes (its probe and reset bits are left, at most 4
  more, against the 8 of its reached timer), or a SYN-RECEIVED row goes back
  to LISTEN (its live bit left, against the 16 of its live bit and its timer).
* Nothing outstanding (`backoff_waiting_first`): the timer is armed one RTO
  on (8 less); a keep-alive and an ACK may be owed (2 more each).
* Data outstanding: the timer is armed one RTO on (8 less) and SND.NXT goes
  back to SND.UNA, so the cursor takes the due timeout's part (one flight
  before and after); the resend cursor is at most 1, the FIN may go again
  (2), the path repair is cancelled. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerScoreboard (ok_inj bind_ok_inv)
open TcpLayerTopTimersBurstSent (timerReached_sat_add_pos)

set_option autoImplicit false

namespace TcpLayerNoHangs

/-- **A retransmission timeout does not raise a row's weight.** -/
theorem retransmit_timeout_weight {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (ordered : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (covered : UserTimeoutCovered row now)
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hreach : reachedAt row.incarnation.timers.retransmit now.val = 1)
    (h : output.Conn.retransmit_timeout iR iM eR eM row now = ok row') :
    rowWeight now.val row' ≤ rowWeight now.val row ∧ (SeatReady row → SeatReady row') := by
  have cleared : conn.Conn.clear_limited_transmit iR iM eR eM
      (TcpLayerRetransmitTimeout.retransmitCancelled row) =
        ok (TcpLayerTopTimersTickRto.clearLimitedTransmit
          (TcpLayerRetransmitTimeout.retransmitCancelled row)) :=
    conn.Conn.clear_limited_transmit_eq iR iM eR eM _
  have base : 8 + 8 * probeAnsBit row + 4 * resetBit row ≤ rowWeight now.val row := by
    unfold rowWeight; rw [tickingAt_false]; omega
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now row').mp h with
  | listen clear _ _ synRcvd _ listen =>
    obtain rfl := ok_inj (clear.symm.trans cleared)
    obtain ⟨rs, row1, _, hspec, hrow1, _, _, hftw, _⟩ :=
      TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM
        (TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit
          (TcpLayerRetransmitTimeout.retransmitCancelled row)))
    rw [hspec] at listen; obtain rfl := ok_inj listen
    have hw := rowWeight_listen now.val (row := row1) (by rw [hrow1]) (by rw [hrow1])
    have hp : probeAnsBit row1 ≤ probeAnsBit row := by
      rw [hrow1]; unfold probeAnsBit; simp only [hftw, Bool.false_eq_true, ↓reduceIte]
      have sameProbe : (TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit
          (TcpLayerRetransmitTimeout.retransmitCancelled row))).incarnation.probe_answered =
          row.incarnation.probe_answered := rfl
      rw [sameProbe]
      cases row.reopen.from_tw <;> simp
    have hr := resetBit_le row1
    have syn : row.incarnation.state = .SynReceived := synRcvd
    have big : 16 + 8 * probeAnsBit row + 4 * resetBit row ≤ rowWeight now.val row := by
      have live := liveBit_of_ne now.val (row := row) (by rw [syn]; intro h; cases h)
      unfold rowWeight; rw [tickingAt_false]; omega
    have hlisten : row1.incarnation.state = .Listen := by rw [hrow1]
    refine ⟨by omega, fun _ => SeatReady.of_state ⟨(by rw [hlisten]; intro h; cases h), (by rw [hlisten]; intro h; cases h)⟩⟩
  | close clear _ _ _ _ _ _ _ closeRow =>
    obtain rfl := ok_inj (clear.symm.trans cleared)
    obtain ⟨c1, _, _, _, c5, c6⟩ := close_row_ticking_zero iR iM eR eM now _ row' closeRow
    have c1' : probeAnsBit row' ≤ probeAnsBit row := c1
    refine ⟨?_, fun _ => SeatReady.of_state ⟨(by rw [c5]; intro h; cases h), (by rw [c5]; intro h; cases h)⟩⟩
    rw [rowWeight_closed now.val c5 c6]
    have := resetBit_le row'
    omega
  | waitingFirst clear _ _ waiting backoff =>
    obtain rfl := ok_inj (clear.symm.trans cleared)
    exact rto_waiting_weight iR iM eR eM now row row' hcfg hbnd hmin hcap ordered covered hreach waiting backoff
  | @retransmit _ x _ _ _ _ _ un rto _ _ _ _ _ t clear _ _ outstanding _ _ _ _ refresh expire _ rtoMs rearm =>
    obtain rfl := ok_inj (clear.symm.trans cleared)
    have hbase := rto_retransmit_weight iR iM eR eM now row x hcfg hbnd hmin hreach outstanding refresh expire
      rtoMs
    cases rearm with
    | keep _ => exact hbase
    | arm resumes arm =>
      obtain ⟨hm_eq, mark⟩ := refresh_cold_mask_spec iR iM eR eM _ _ refresh
      have same : ((rtoC row).incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) :=
        TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred row
      have kept : ((TcpLayerRetransmitTimeout.coldMask (rtoC row)).val &&& conn.COLD_DEFERRED.val) =
          (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
        unfold TcpLayerRetransmitTimeout.coldMask
        split
        · exact (TcpLayerTopInv.or_cold_rx_deferred _).trans same
        · exact same
      have unmarked := TcpEffect.marked_clear (row := TcpLayerRetransmitTimeout.rearmed (rtoC row) x t un now rto)
        (mark.trans (kept.trans hnodef))
      rw [unmarked, TcpEffect.arm_idle_eq] at arm
      obtain rfl := ok_inj arm
      set r_re := TcpLayerRetransmitTimeout.rearmed (rtoC row) x t un now rto
      have hst_sr : r_re.incarnation.state = .SynReceived := by
        simp only [Bool.and_eq_true] at resumes
        exact ((TcpEffect.halfOpenPassive_iff _).mp resumes.1).1
      have hp_eq : probeAnsBit (TcpEffect.armed r_re) = probeAnsBit row := by
        unfold probeAnsBit r_re TcpLayerRetransmitTimeout.rearmed
        dsimp only [TcpEffect.armed]
        rw [hm_eq]; rfl
      have hidle_le : reachedAt (TcpEffect.armed r_re).incarnation.timers.idle now.val ≤
          reachedAt r_re.incarnation.timers.idle now.val := by
        have due : row.incarnation.timers.retransmit.val ≤ now.val ∧
            row.incarnation.timers.retransmit.val < seq.FAR.val := by
          unfold reachedAt at hreach
          by_contra early
          rw [ite_eq_right fun reached => early reached.symm] at hreach
          cases hreach
        have htr : timerReached (TcpEffect.armed r_re).incarnation.timers.idle now ≤
            timerReached row.incarnation.timers.idle now := by
          rcases retransmit_timeout_burst iR iM eR eM now row _ hcfg hbnd hmin hcap ordered covered hnodef due h with
            hlt | ⟨_, ⟨_, _, hcl, _⟩ | ⟨_, hls, _, _⟩⟩ | ⟨_, _, _, _, _, hid, _, _⟩
          · rw [hp_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
          · change r_re.incarnation.state = .Closed at hcl
            rw [hst_sr] at hcl; cases hcl
          · change r_re.incarnation.state = .Listen at hls
            rw [hst_sr] at hls; cases hls
          · exact hid
        have hid_same : r_re.incarnation.timers.idle = row.incarnation.timers.idle :=
          congrArg (fun y => y.incarnation.timers.idle) hm_eq
        rw [hid_same]; exact htr
      refine ⟨le_trans ?_ hbase.1, hbase.2⟩
      unfold rowWeight
      rw [tickingAt_false, tickingAt_false]
      have hfp : flightPart now.val false (TcpEffect.armed r_re) = flightPart now.val false r_re := rfl
      have live : reachedAt (TcpEffect.armed r_re).incarnation.timers.idle now.val +
          liveBit now.val (TcpEffect.armed r_re) ≤
          reachedAt r_re.incarnation.timers.idle now.val + liveBit now.val r_re :=
        liveCount_idle_mono rfl id (le_refl _) hidle_le
      rw [hfp]
      change 8 * (reachedAt r_re.incarnation.timers.time_wait now.val + twFarBit now.val r_re +
          reachedAt (TcpEffect.armed r_re).incarnation.timers.idle now.val +
          reachedAt r_re.incarnation.timers.retransmit now.val +
          reachedAt r_re.incarnation.timers.ack now.val + liveBit now.val (TcpEffect.armed r_re)) +
          8 * probeAnsBit r_re + 4 * resetBit r_re + flightPart now.val false r_re ≤ _
      omega

end TcpLayerNoHangs
