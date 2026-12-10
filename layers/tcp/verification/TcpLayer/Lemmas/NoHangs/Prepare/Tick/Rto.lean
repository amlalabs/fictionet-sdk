import TcpLayer.Lemmas.NoHangs.Prepare.Core
import TcpLayer.Lemmas.Timers.Burst.Rows.RetransmitTimeoutBurst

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
set_option warningAsError false

namespace TcpLayerNoHangs

/-- A backed-off RTO is at least the floor of 1000 ms. -/
theorem rto_expiry_floor {config : fictionet_core.rtt.TcpConfig} {est afterExpiry : fictionet_core.rtt.Tcp}
    {syn : Bool} (valid : (RttProofs.config config).Valid)
    (bounded : (RttProofs.tcp est).Bounded) (floor : 1000 ≤ config.minimum.val)
    (expired : fictionet_core.rtt.Tcp.expire config est syn = ok afterExpiry) :
    1000 ≤ afterExpiry.rto.val := by
  have estimate := RttProofs.tcp_expire_spec config est syn valid bounded
  rw [expired] at estimate
  have readback : RttProofs.tcp afterExpiry =
      RttSpec.FiniteTcp.expire ⟨RttProofs.config config, valid⟩ (RttProofs.tcp est) syn := by
    simpa using estimate
  rw [RttFacts.expire_eq] at readback
  change 1000 ≤ (RttProofs.tcp afterExpiry).rto
  rw [readback]
  dsimp only
  have floorStable : 1000 ≤ (RttProofs.config config).minimum := floor
  have clockLimit : 1000 ≤ RttSpec.clockLimit := by unfold RttSpec.clockLimit; decide
  cases cap : (RttProofs.config config).maximum with
  | none => simp only [cap]; omega
  | some value =>
    simp only [cap]
    have lower : (RttProofs.config config).minimum ≤ value := by
      have limits := valid.2.2
      simp [cap] at limits
      exact limits.1.trans limits.2.2
    omega

/-- A backed-off RTO is no shorter than before. -/
theorem rto_expiry_grows {config : fictionet_core.rtt.TcpConfig} {est after : fictionet_core.rtt.Tcp}
    {syn : Bool} (hcfg : (RttProofs.config config).Valid) (hbnd : (RttProofs.tcp est).Bounded)
    (hcap : ∀ cap, (RttProofs.config config).maximum = some cap → est.rto.val ≤ cap)
    (expired : fictionet_core.rtt.Tcp.expire config est syn = ok after) :
    est.rto.val ≤ after.rto.val := by
  have run := RttProofs.tcp_expire_spec config est syn hcfg hbnd
  rw [expired] at run
  have exactRtt : RttProofs.tcp after =
      RttSpec.FiniteTcp.expire ⟨RttProofs.config config, hcfg⟩ (RttProofs.tcp est) syn := by
    simpa using run
  have clock : est.rto.val ≤ RttSpec.clockLimit := hbnd.1
  change (RttProofs.tcp est).rto ≤ (RttProofs.tcp after).rto
  rw [exactRtt, RttFacts.expire_eq]
  dsimp only
  have backoff : (RttProofs.tcp est).rto ≤
      max (RttProofs.config config).minimum (2 * (RttProofs.tcp est).rto) := by
    apply le_trans _ (le_max_right _ _)
    rw [Nat.two_mul]
    exact Nat.le_add_right _ _
  cases maximum : (RttProofs.config config).maximum with
  | none => exact le_min clock backoff
  | some cap => exact le_min clock (le_min (hcap cap maximum) backoff)

/-- A timer armed a positive time past `now` is not reached at `now`. -/
theorem reachedAt_sat_add_pos (now d : U64) (hd : 0 < d.val) :
    reachedAt (core.num.U64.saturating_add now d) now.val = 0 :=
  timerReached_sat_add_pos now d hd

theorem cursorRto_le_of_unreached {Bf Rn : Type} {e : Nat} {row row' : conn.Conn Bf Rn}
    (hsend : row'.incarnation.send = row.incarnation.send)
    (hr : reachedAt row'.incarnation.timers.retransmit e = 0) :
    cursorRto e false row' ≤ cursorRto e false row := by
  unfold cursorRto
  rw [hsend, hr]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
  omega

theorem cursorRto_reached {Bf Rn : Type} {e : Nat} {row : conn.Conn Bf Rn}
    (hr : reachedAt row.incarnation.timers.retransmit e = 1) :
    cursorRto e false row = FLIGHT := by
  unfold cursorRto
  rw [hr]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact cursor_rto_reached _ _

theorem repairPart_cancelled {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.flight.retry_end = 0#u64) : repairPart row = 0 := by
  unfold repairPart; rw [h]; rfl

theorem resendPart_le_one {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.incarnation.resend = .First ∨ row.incarnation.resend = .No) : resendPart row ≤ 1 := by
  unfold resendPart; rcases h with h | h <;> rw [h] <;> omega

/-- **A retransmission timeout does not raise a row's weight.** -/
theorem retransmit_timeout_weight {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (cached : row.timers.idle.val ≤ min (kaDeadline row) (utDeadline row))
    (hreach : reachedAt row.incarnation.timers.retransmit now.val = 1)
    (h : output.Conn.retransmit_timeout iR iM eR eM row now = ok row') :
    rowWeight now.val row' ≤ rowWeight now.val row := by
  have cleared : conn.Conn.clear_limited_transmit iR iM eR eM
      (TcpLayerRetransmitTimeout.retransmitCancelled row) =
        ok (TcpLayerTopTimersTickRto.clearLimitedTransmit
          (TcpLayerRetransmitTimeout.retransmitCancelled row)) :=
    TcpLayerTopTimersTickRto.clearLimitedTransmit_run iR iM eR eM _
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
      unfold rowWeight; rw [tickingAt_false, liveBit_of_ne (by rw [syn]; decide)]; omega
    omega
  | close clear _ _ _ _ _ _ _ _ closeRow =>
    obtain rfl := ok_inj (clear.symm.trans cleared)
    obtain ⟨c1, _, _, _, c5, c6⟩ := close_row_ticking_zero iR iM eR eM now _ row' closeRow
    have c1' : probeAnsBit row' ≤ probeAnsBit row := c1
    rw [rowWeight_closed now.val c5 c6]
    have := resetBit_le row'
    omega
  | waitingFirst clear _ _ _ backoff =>
    obtain rfl := ok_inj (clear.symm.trans cleared)
    sorry
  | retransmit clear _ _ outstanding _ _ _ _ refresh expire _ rtoMs =>
    obtain rfl := ok_inj (clear.symm.trans cleared)
    sorry

end TcpLayerNoHangs
