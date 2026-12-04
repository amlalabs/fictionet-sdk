import TcpLayer.Lemmas.Frame
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
/-! # Phase 4 (`TcpLayerTopTimersTickRtoShape`): the run of an RTO backoff

`TickRtoBackoff row now` is the branch of `Conn::tick` (`layers/tcp/src/output.rs`
`pub fn tick`) at `now` that backs the retransmission timer off: TIME-WAIT is not due,
the wake is reached, `idle_due` does not close the row (`IdleNoClose`), the
retransmission timer is reached with something outstanding (`send.una < send.max`), and
`retransmit_timeout` neither closes the row nor returns it to LISTEN or TIME-WAIT: R2 is
not reached, or the zero-window probe was answered (`¬ RtoR2Hit`).

* `idleKept_more`: the fields `idle_due` keeps beyond `idleKept_fields`.
* `tick_rto_shape_with_estimate`: retains the estimator through the actual backoff
  and its tail. `tick_rto_shape` projects the original result.
* `tick_rto_shape`: on such a row the tick is `idle_due` keeping the row,
  `retransmit_timeout` on it, and the tail (delayed ACK, persist, wake settle), as
  `output_tick_spec` states them.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCalmTail
open TcpLayerTopFrame
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickRtoShape

private local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-- R2 reached in `retransmit_timeout` (`output.rs`): the stall of the oldest
outstanding octet (or of the zero-window probe) is at least R2 old, and the probe was
not answered. The `r2Hit` of `retransmit_timeout_spec`. -/
def RtoR2Hit {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  let syn : Bool := decide (row.send.una = row.send.iss)
  let zwp : Bool := !syn && (row.send.window == 0#u64)
  let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
  let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
  since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
    r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
    ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
      row.probe_answered = conn.Answered.Yes)

/-- The delivery advice threshold for the actual retransmit timeout. -/
def RtoR1Due {B E : Type} (row : conn.Conn B E) (_now : U64) : Prop :=
  let syn : Bool := decide (row.send.una = row.send.iss)
  let zwp : Bool := !syn && (row.send.window == 0#u64)
  let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
  since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧
    ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
      row.probe_answered = conn.Answered.Yes)

/-- `retransmit_timeout`'s persist-probe case: the window is zero and nothing
is in flight beyond the octet at SND.UNA first sent as a probe. -/
def rtoProbe {B E : Type} (row : conn.Conn B E) : Bool :=
  (!(decide (row.send.una = row.send.iss)) && (row.send.window == 0#u64)) &&
    !TcpLayerTier1.flightBeyondProbe row.incarnation

/-- An expiry clears ECN pacing and leaves the received ECE signal intact.
Outside a persist-probe expiry, an ECN connection owes CWR, and its reduction
window runs to SND.MAX (RFC 3168 section 6.1.2). Every expiry, a
zero-window probe's included, sets `reduced_until` to SND.MAX
(layers/tcp/src/output.rs:1751). -/
def EcnBackoff {B E : Type} (row row' : conn.Conn B E) : Prop :=
  row'.ecn.ece_owed = row.ecn.ece_owed ∧ row'.ecn.timer_hold = false ∧
    row'.ecn.cwr_owed =
      (if rtoProbe row then row.ecn.cwr_owed else
        match row.agreed.ecn with | .Off => row.ecn.cwr_owed | .On => true) ∧
    row'.ecn.reduced_until = row.send.max

/-- The congestion state after the timer expires. A zero-window probe
keeps the window sizes and an ordinary timeout applies the loss rule. -/
def CongestionBackoff {B E : Type} (row : conn.Conn B E) (after : congestion.Congestion) : Prop :=
  let zwp : Bool := !(decide (row.send.una = row.send.iss)) && (row.send.window == 0#u64)
  let cubic : Bool := match row.settings.algorithm with | .Cubic => true | .Reno => false
  after.mss = row.congestion.mss ∧ after.duplicate_acks = 0#u64 ∧
  after.recover.val = row.send.max.val - 1 ∧
  after.recovery = (if zwp then .None else .Timeout) ∧
  after.round_end = row.congestion.round_end ∧
  (rtoProbe row = true → after.cwnd = row.congestion.cwnd ∧ after.ssthresh = row.congestion.ssthresh) ∧
  (rtoProbe row = false → after.cwnd = row.congestion.mss ∧
    after.ssthresh.val = (if row.send.una < row.send_cold.timer_resent_end then row.congestion.ssthresh.val
      else lossThresholdFor cubic (row.send.max.val - row.send.una.val) row.congestion.mss.val))

/-- A timeout leaves no fast recovery: the row is in timeout recovery, or none
when probing a zero window. -/
theorem CongestionBackoff.not_fast {B E : Type} {row : conn.Conn B E}
    {after : congestion.Congestion} (h : CongestionBackoff row after) :
    after.recovery ≠ .Fast := by
  intro e
  have hr := h.2.2.2.1
  rw [e] at hr
  split at hr
  · exact nomatch hr
  · exact nomatch hr

/-- A timeout keeps cwnd and ssthresh within the largest window, 65535 * 2^14
octets: cwnd becomes one SMSS (or stays when probing a zero window) and
ssthresh stays or becomes the loss threshold of a flight of at most
1073741826 octets (RFC 5681 section 3.1 equation (4), RFC 9438 section 4.6). -/
theorem CongestionBackoff.le_largest {B E : Type} {row : conn.Conn B E}
    {after : congestion.Congestion} (h : CongestionBackoff row after)
    (hcw : row.congestion.cwnd.val ≤ 1073725440) (hss : row.congestion.ssthresh.val ≤ 1073725440)
    (hmss : row.congestion.mss.val ≤ 65535)
    (hfl : row.send.max.val - row.send.una.val ≤ 1073741826) :
    after.cwnd.val ≤ 1073725440 ∧ after.ssthresh.val ≤ 1073725440 := by
  dsimp only [CongestionBackoff] at h
  obtain ⟨hm, -, -, -, -, hz, hnz⟩ := h
  cases hzwp : rtoProbe row
  · obtain ⟨hc, hs⟩ := hnz hzwp
    refine ⟨by rw [hc]; omega, ?_⟩
    rw [hs]
    split
    · exact hss
    · cases row.settings.algorithm <;>
        simp only [lossThresholdFor, lossThreshold, ↓reduceIte, Bool.false_eq_true] <;> omega
  · obtain ⟨hc, hs⟩ := hz hzwp
    rw [hc, hs]
    exact ⟨hcw, hss⟩

/-- A timeout with our SYN unacknowledged (SND.UNA = ISS, so no zero-window
probe) leaves a window of one SMSS (RFC 5681 section 3.1, RFC 6298 section
5.7). -/
theorem CongestionBackoff.cwnd_le_mss {B E : Type} {row : conn.Conn B E}
    {after : congestion.Congestion} (h : CongestionBackoff row after)
    (hui : row.send.una = row.send.iss) : after.cwnd.val ≤ after.mss.val := by
  obtain ⟨hmss, -, -, -, -, -, hopen⟩ := h
  have hz : rtoProbe row = false := by
    simp [rtoProbe, hui]
  rw [(hopen hz).1, hmss]

private theorem congestion_backoff_values {B E : Type} (row : conn.Conn B E)
    (after : congestion.Congestion) (cubicAfter : congestion.Cubic)
    (mss : row.congestion.mss.val ≤ 65535)
    (zero : rtoProbe row = true → after = { row.congestion with
        duplicate_acks := 0#u64
        recovery := .None
        recover := after.recover } ∧ after.recover.val = row.send.max.val - 1)
    (openWindow : let zwp : Bool :=
      !(decide (row.send.una = row.send.iss)) && (row.send.window == 0#u64)
      rtoProbe row = false →
      (row.settings.algorithm = .Reno →
        ∃ (flight : U64) (cut : congestion.Congestion),
          flight.val = row.send.max.val - row.send.una.val ∧
          congestion.timeout row.congestion flight row.send.max
            (row.send.una < row.send_cold.timer_resent_end) = ok cut ∧
          after = (if zwp then { cut with recovery := .None } else cut)) ∧
      (row.settings.algorithm = .Cubic →
        ∃ (flight : U64) (cut : congestion.Congestion),
          flight.val = row.send.max.val - row.send.una.val ∧
          congestion.cubic_timeout row.congestion row.cc.cubic flight row.send.max
            (row.send.una < row.send_cold.timer_resent_end) = ok (cut, cubicAfter) ∧
          after = (if zwp then { cut with recovery := .None } else cut))) :
    CongestionBackoff row after ∧ after.repair = row.congestion.repair := by
  unfold CongestionBackoff
  dsimp only at openWindow ⊢
  set zwp : Bool := !(decide (row.send.una = row.send.iss)) && (row.send.window == 0#u64) with hzwp
  cases probe : rtoProbe row with
  | true =>
    have window : zwp = true := by
      simp only [rtoProbe, Bool.and_eq_true] at probe
      rw [hzwp, Bool.and_eq_true]; exact probe.1
    obtain ⟨fields, recover⟩ := zero probe
    refine ⟨⟨?_, ?_, recover, ?_, ?_, fun _ => ?_, fun impossible => by cases impossible⟩, by rw [fields]⟩
    · rw [fields]
    · rw [fields]
    · rw [window, fields]; rfl
    · rw [fields]
    · rw [fields]
      exact ⟨rfl, rfl⟩
  | false =>
    obtain ⟨reno, cubic⟩ := openWindow probe
    have keep : ∀ cut : congestion.Congestion, cut.recovery = .Timeout →
        (if zwp then { cut with recovery := .None } else cut).recovery =
          (if zwp then .None else .Timeout) := by
      intro cut h; cases zwp <;> simp [h]
    cases algorithm : row.settings.algorithm with
    | Reno =>
      obtain ⟨flight, cut, size, run, hafter⟩ := reno algorithm
      obtain ⟨next, actual, cwnd, smss, dup, state, recover, threshold, ⟨round, repair⟩⟩ :=
        TcpLayerTopTimersTickRto.congestion_timeout_spec row.congestion flight row.send.max
          (row.send.una < row.send_cold.timer_resent_end) mss
      have eq : cut = next := ok_inj (run.symm.trans actual)
      subst cut
      subst hafter
      have proj : ∀ {α : Type} (f : congestion.Congestion → α),
          (∀ c : congestion.Congestion, f { c with recovery := .None } = f c) →
          f (if zwp then { next with recovery := .None } else next) = f next := by
        intro α f hf; cases zwp <;> simp [hf]
      refine ⟨⟨(proj (·.mss) (fun _ => rfl)).trans smss,
        (proj (·.duplicate_acks) (fun _ => rfl)).trans dup,
        (proj (·.recover.val) (fun _ => rfl)).trans recover, keep next state,
        (proj (·.round_end) (fun _ => rfl)).trans round, ?_, ?_⟩,
        (proj (·.repair) (fun _ => rfl)).trans repair⟩
      · intro impossible; exact absurd impossible (by decide)
      intro _
      refine ⟨(proj (·.cwnd) (fun _ => rfl)).trans cwnd, ?_⟩
      refine (proj (·.ssthresh.val) (fun _ => rfl)).trans ?_
      simpa [size, lossThresholdFor, lossThreshold] using threshold
    | Cubic =>
      obtain ⟨flight, cut, size, run, hafter⟩ := cubic algorithm
      obtain ⟨next, nextCubic, actual, cwnd, smss, dup, state, recover, threshold, ⟨round, repair⟩⟩ :=
        TcpLayerTopTimersTickRto.congestion_cubic_timeout_spec row.congestion row.cc.cubic flight
          row.send.max (row.send.una < row.send_cold.timer_resent_end) mss
      have eq : cut = next := (Prod.mk.inj (ok_inj (run.symm.trans actual))).1
      subst cut
      subst hafter
      have proj : ∀ {α : Type} (f : congestion.Congestion → α),
          (∀ c : congestion.Congestion, f { c with recovery := .None } = f c) →
          f (if zwp then { next with recovery := .None } else next) = f next := by
        intro α f hf; cases zwp <;> simp [hf]
      refine ⟨⟨(proj (·.mss) (fun _ => rfl)).trans smss,
        (proj (·.duplicate_acks) (fun _ => rfl)).trans dup,
        (proj (·.recover.val) (fun _ => rfl)).trans recover, keep next state,
        (proj (·.round_end) (fun _ => rfl)).trans round, ?_, ?_⟩,
        (proj (·.repair) (fun _ => rfl)).trans repair⟩
      · intro impossible; exact absurd impossible (by decide)
      intro _
      refine ⟨(proj (·.cwnd) (fun _ => rfl)).trans cwnd, ?_⟩
      refine (proj (·.ssthresh.val) (fun _ => rfl)).trans ?_
      simpa [size, lossThresholdFor, Nat.mul_comm 7] using threshold

/-- A timeout saves the previous recovery window if it terminates fast recovery.
The frontier of already emitted timer retransmissions stays where it was. -/
def LossWindowBackoff {B E : Type} (row after : conn.Conn B E) : Prop :=
  after.send_cold.timer_resent_end = row.send_cold.timer_resent_end ∧
    (row.congestion.recovery = .Fast →
      after.send_cold.prev_loss_start.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
      after.send_cold.prev_loss_end.val =
        min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
    (row.congestion.recovery ≠ .Fast →
      after.send_cold.prev_loss_start = row.send_cold.prev_loss_start ∧
      after.send_cold.prev_loss_end = row.send_cold.prev_loss_end)

/-- The facts about the installed live row needed by the slot invariant. -/
structure BackoffHostFields {B E : Type} (row after : conn.Conn B E) (now : U64) : Prop where
  clock_eq : after.now = now
  generation_eq : after.generation = row.generation
  reset_eq : after.reset = row.reset
  deferred_eq : (after.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val)
  cold_sound : ColdMaskSound after
  advice : RtoR1Due row now →
    after.reports = TcpLayerTopTimersTickReturnRows.r1Reports row ∧
    after.retrans.negative_advice_owed = true
  no_advice : ¬ RtoR1Due row now →
    after.reports = row.reports ∧ after.retrans.negative_advice_owed = row.retrans.negative_advice_owed
  rtt_bounded : (RttProofs.tcp after.rtt).Bounded
  rto_lower : 1000 ≤ after.rtt.rto.val
  rto_upper : after.rtt.rto.val ≤ 60000
  congestion_wf : CongestionWf after.congestion after.cc.cubic
  sacked_eq : after.sacked = { row.sacked with len := 0#usize, dropped := 0#u64 }
  persist_eq : after.timers.persist = seq.FAR ∨
    (after.timers.persist = now ∧ row.send.una ≠ row.send.iss) ∨
    after.timers.persist = row.timers.persist
  wake_eq : after.timers.wake.val = min after.timers.retransmit.val
    (min after.timers.ack.val (min after.timers.time_wait.val
      (min after.timers.persist.val after.timers.idle.val)))
  time_wait_eq : after.timers.time_wait = row.timers.time_wait
  rtt_config_eq : after.rtt_config = row.rtt_config
  close_report_eq : after.reports.close = row.reports.close
  syn_limit_eq : after.retrans.r2_syn_ms = row.retrans.r2_syn_ms
  ack_delay_eq : after.ack_delay_ms = row.ack_delay_ms
  challenge_eq : after.challenge = row.challenge
  tx_base_sum_eq : after.tx_base_sum = row.tx_base_sum
  tx_max_len_eq : after.tx_max_len = row.tx_max_len
  reopen_eq : after.reopen = row.reopen
  keep_alive_from_le : after.keep_alive_from.val ≤ now.val
  ts_offset_eq : after.send_cold.ts_offset = row.send_cold.ts_offset
  resend_none : after.resend = .No ∨ (after.resend = .First ∧ after.congestion.recovery = .None)
  counted_expiry : after.retrans.retransmissions = rtoExpiryCount row
  handoff_eq : after.retrans.first_handoff = row.retrans.first_handoff
  isn_eq : after.isn = row.isn
  isn_chosen_at_eq : after.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at
  cubic_probe : after.cc.cubic.epoch_active = true →
    (row.cc.cubic.epoch_active = true → row.settings.algorithm = .Cubic) →
    after.cc.cubic = row.cc.cubic ∧ rtoProbe row = true
  last_keep_alive_eq : after.last_keep_alive = row.last_keep_alive
  /-- `retransmit_timeout` starts with `clear_limited_transmit`, and nothing after it writes
  the credit: a credit owed only with `COLD_LIMITED` set is gone. -/
  limited_zero : (row.send_cold.limited_credit ≠ 0#u8 →
      (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0) →
    after.send_cold.limited_credit = 0#u8
  /-- The mask refresh keeps the `COLD_IW` bit. -/
  iw_eq : (after.cold_mask.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val)
  /-- Only Limited Transmit's fields of `send_cold` are cleared: the initial window's count stays. -/
  iw_sent_eq : after.send_cold.iw_sent = row.send_cold.iw_sent

/-- The branch of `output.Conn.tick` at `now` that backs off the retransmission timer,
as conditions on the row before the tick. -/
def TickRtoBackoff {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  ¬ (row.state = conn.State.TimeWait ∧
      ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) ∧
  (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∧
  IdleNoClose row now ∧
  (row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val) ∧
  row.send.una.val < row.send.max.val ∧
  ¬ RtoR2Hit row now

/-- The parts a retransmission backoff can change, including its idle and
delayed ACK work. The row clock can advance under `Part.Same`. -/
def backoffChangedParts : List Part :=
  [.keepAliveFrom, .ecnState, .retransState, .congestion, .cubic, .sendColdLoss,
    .sendNext, .timersRetransmit, .rtt, .karn, .ackOwed, .timersAck, .resend]

/-- The fields `idle_due` keeps beyond `idleKept_fields`. -/
theorem idleKept_more {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (h : IdleKept row row' now) :
    row'.probe_answered = row.probe_answered ∧ row'.agreed = row.agreed ∧ row'.cc = row.cc ∧
    row'.send_cold = row.send_cold ∧ row'.sacked = row.sacked ∧ row'.karn = row.karn ∧
    row'.resend = row.resend ∧ row'.opened = row.opened ∧ row'.reopen = row.reopen ∧
    row'.idle = row.idle ∧ row'.user_timeout_ms = row.user_timeout_ms ∧
    row'.keep_alive_ms = row.keep_alive_ms ∧ row'.outstanding_since = row.outstanding_since ∧
    row'.recv_cold = row.recv_cold ∧ row'.timers.time_wait = row.timers.time_wait := by
  rcases h with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `idle_due` keeps the ISN state. -/
theorem idleKept_isn {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (h : IdleKept row row' now) : row'.isn = row.isn := by
  rcases h with rfl | ⟨_, _, _, _, _, _, hr1, rfl, _⟩
  · rfl
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl

theorem idleKept_isn_chosen_at {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (h : IdleKept row row' now) :
    row'.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by
  rcases h with rfl | ⟨_, _, _, _, _, _, hr1, rfl, _⟩
  · rfl
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl

/-- `RtoR2Hit` reads only fields `idle_due` keeps. -/
theorem rtoR2Hit_idleKept {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (h : IdleKept row row' now) : RtoR2Hit row' now ↔ RtoR2Hit row now := by
  rcases h with rfl | ⟨_, _, _, _, _, _, alive, rfl, _⟩
  · rfl
  rcases alive with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl

private theorem idle_preserves_backoff_parts {B E : Type} {row after : conn.Conn B E} {now : U64}
    (step : IdleKept ({ ({ row with now := now } : conn.Conn B E) with owes := true } :
      conn.Conn B E) after now) (forward : row.now.val ≤ now.val)
    (outstanding : row.send.una.val < row.send.max.val) :
    ∀ part, part ∉ backoffChangedParts → part.Same row after := by
  intro part outside
  rcases step with rfl | ⟨_, prior, ka, ut, it, wt, alive, rfl, _⟩
  · cases part <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer, forward]
  rcases alive with rfl | ⟨_, _, ⟨_, empty, rfl⟩ | rfl⟩
  · cases part <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer, forward]
  · have emptyFlight : row.send.max = row.send.una := empty
    exact ((Nat.ne_of_lt outstanding) (congrArg UScalar.val emptyFlight.symm)).elim
  · cases part <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer, forward]
    exact False.elim (outside (by decide))

private theorem idle_preserves_slot_constants {B E : Type} {row after : conn.Conn B E} {now : U64}
    (step : IdleKept ({ ({ row with now := now } : conn.Conn B E) with owes := true } :
      conn.Conn B E) after now) :
    after.ack_delay_ms = row.ack_delay_ms ∧ after.challenge = row.challenge ∧
      after.tx_base_sum = row.tx_base_sum ∧ after.tx_max_len = row.tx_max_len := by
  rcases step with rfl | ⟨_, prior, ka, ut, it, wt, alive, rfl, _⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  rcases alive with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The run of an RTO backoff.** On a row of slot `i` at the host clock,
`Conn::tick` in the branch `TickRtoBackoff` is: `idle_due` keeping the row (`IdleKept`),
`retransmit_timeout` on that row (giving `r2`), and the tail on `r2`
(`output_tick_spec`). The row has a four-tuple: a CLOSED or LISTEN row has no wake. -/
theorem tick_rto_shape_with_estimate
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cs l clk ro ao i row)
    (hnow : now = clk)
    (hbr : TickRtoBackoff row now)
    (hrun : output.Conn.tick bR bM eR eM row now = ok row1) :
    (RttProofs.tcp row1.rtt).estimate = (RttProofs.tcp row.rtt).estimate ∧
    HasFourTuple row.state ∧
    ∃ (rowI r2 : conn.Conn Bf Rn) (a' : Bool) (at' pt' wt' : U64),
      (IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI now ∧
        row1.keep_alive_from = rowI.keep_alive_from ∧
        row1.keep_alive_owed = rowI.keep_alive_owed ∧
        row1.keep_alive_at = rowI.keep_alive_at ∧
        row1.user_timeout_at = rowI.user_timeout_at ∧
        row1.timers.idle = rowI.timers.idle) ∧
      output.Conn.retransmit_timeout bR bM eR eM rowI now = ok r2 ∧
      (if r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
       then a' = true ∧ at' = seq.FAR
       else a' = r2.ack_owed ∧ at' = r2.timers.ack) ∧
      (if (r2.timers.persist.val ≤ now.val ∧ r2.timers.persist.val < seq.FAR.val) ∧
          (r2.send_buffer.len.val - (r2.send.next.val - r2.send.una.val) = 0 ∨
           r2.send.max ≠ r2.send.una ∨
           r2.state = .SynSent ∨ r2.state = .SynReceived)
       then pt' = seq.FAR
       else pt' = r2.timers.persist) ∧
      wt'.val = min r2.timers.retransmit.val
        (min at'.val (min r2.timers.time_wait.val (min pt'.val r2.timers.idle.val))) ∧
      row1 = { r2 with
        incarnation.ack_owed := a',
        incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } } ∧
      row1.karn.active = false ∧
      row1.timers.retransmit.val = min (now.val + row1.rtt.rto.val) seq.FAR.val ∧
      row1.rtt.rto.val = min 60000 (2 * row.rtt.rto.val) ∧
      row1.rtt.short_syn_timeout =
        (row.rtt.short_syn_timeout || decide (row.send.una = row.send.iss)) ∧
      (row1.retrans.una_since = row.retrans.una_since ∧
        row1.retrans.retry_since = row.retrans.retry_since) ∧
      row1.retrans.probe_since = row.retrans.probe_since ∧
      (row1.retrans.r1_advised = true ↔ row.retrans.r1_advised = true ∨ RtoR1Due row now) ∧
      (row1.timers.ack = seq.FAR ∨ row1.timers.ack = row.timers.ack) ∧
      (row.ack_owed = true → row1.ack_owed = true) ∧
      (row1.ack_owed = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR) ∧
      row1.send.next = (if row.send.una = row.send.iss then row.send.iss else row.send.una) ∧
      row.keep_alive_from.val ≤ row1.keep_alive_from.val ∧
      EcnBackoff row row1 ∧
      CongestionBackoff row row1.congestion ∧
      LossWindowBackoff row row1 ∧ BackoffHostFields row row1 now ∧ row1.owes = true ∧
      (row1.timers.ack = row.timers.ack ∨ row1.ack_owed = true) ∧
      ∀ p, p ∉ backoffChangedParts → p.Same row row1 := by
  subst hnow
  obtain ⟨htw, hw, hno, hrt, hlt, noR2⟩ := hbr
  have hcl := h.slot_wf.closed
  have hli := h.slot_wf.listener
  have hfr := h.slot_wf.connected
  have hft : HasFourTuple row.state := by
    have hwf : row.timers.wake ≠ seq.FAR := fun he => by
      rw [he] at hw; exact Nat.lt_irrefl _ hw.2
    cases hs : row.state with
    | Closed => exact absurd (hcl hs).2.1 hwf
    | Listen => exact absurd (hli hs).1 hwf
    | _ => trivial
  obtain ⟨cycle, a2, a3, a4, maxBound, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, a21, _, _, _,
    _, a26, _⟩ := hfr hft
  have hle : row.now.val ≤ now.val := h.row_now_le
  have hnow' : (if row.now.val < now.val then now else row.now) = now := by
    split
    · rfl
    · rename_i hn
      exact UScalar.eq_of_val_eq (by omega)
  have hidle : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row) := by
    obtain ⟨e1, _, e3, e4, -⟩ := h.idle_deadlines_exact
    exact ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now (fun _ => a2)
    (by omega) (span_of_room a6) a26.1 h.rtt_min_floor.2 a17 a18 a19 a20 hidle
  dsimp only at hspec
  rw [hnow'] at hspec
  obtain ⟨row', htick, _, _, hwake⟩ := hspec
  rw [hrun] at htick
  have hr1 : row1 = row' := ok_inj htick
  subst hr1
  obtain ⟨closed, rowI, hidl, _, hcf⟩ := hwake ⟨hw, htw⟩
  obtain ⟨rI', hI'⟩ := idle_due_kept_of bR bM eR eM
    ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) now
    (fun _ => a2) hidle ⟨hno.1, fun hf => hno.2 hf⟩
  have hpair : (closed, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
  have hcl0 : closed = false := (Prod.mk.inj hpair).1
  have hrI : rowI = rI' := (Prod.mk.inj hpair).2
  subst hcl0
  subst hrI
  obtain ⟨hk, _⟩ := idle_due_kept bR bM eR eM
    ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) rowI now
    (fun _ => a2) hidle hI'
  have lkaI := TcpLayerTopTimersTickCalmIdle.idleKept_last_keep_alive hk
  obtain ⟨_, _, _, _, _, _, f7, _, _, f10, _, f12, f13, _, f15, f16, f17, timeWait, f19, f20, f21⟩ :=
    idleKept_fields hk
  have ⟨sameAdvice, expiryCount, settings⟩ :
      (RtoR1Due rowI now ↔ RtoR1Due row now) ∧
      rtoExpiryCount rowI = rtoExpiryCount row ∧ rowI.settings = row.settings := by
    rcases hk with rfl | ⟨_, _, _, _, _, _, alive, rfl, _⟩
    · exact ⟨Iff.rfl, rfl, rfl⟩
    rcases alive with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact ⟨Iff.rfl, rfl, rfl⟩
  have hrtI : rowI.timers.retransmit.val ≤ now.val ∧ rowI.timers.retransmit.val < seq.FAR.val := by
    rw [f15]; exact hrt
  have hltI : rowI.send.una.val < rowI.send.max.val := by rw [f10]; exact hlt
  obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, hwt, hrow1⟩ := hcf rfl
  have flight : rowI.send.max ≠ rowI.send.una := by
    intro same
    rw [same] at hltI
    exact Nat.lt_irrefl _ hltI
  have takeRto : ¬ ((decide (rowI.send.max = rowI.send.una) && rowI.ecn.timer_hold) = true) := by
    simp [flight]
  have hstep' : output.Conn.retransmit_timeout bR bM eR eM rowI now = ok row2 := by
    simpa only [hrtI, takeRto, and_self, Bool.false_eq_true, ↓reduceIte] using hstep
  have noR2AfterIdle : ¬ RtoR2Hit rowI now := fun reached =>
    noR2 ((rtoR2Hit_idleKept hk).mp reached)
  have timeoutEstimate := TcpLayerTopTimersTickRto.retransmit_timeout_backoff_estimate
    bR bM eR eM rowI row2 now (Nat.le_of_lt hltI) (by rw [f10]; exact span_of_room a6)
    (by rw [f19]; exact a26.1) (by rw [f21]; exact h.rtt_min_floor.2)
    (by rw [f21]; exact a17) (by rw [f20]; exact a18)
    (by rw [f20]; exact a19) (by rw [f20]; exact a20) noR2AfterIdle hstep'
  have finalEstimate : (RttProofs.tcp row1.rtt).estimate =
      (RttProofs.tcp row.rtt).estimate := by
    simpa only [hrow1, f20] using timeoutEstimate
  obtain ⟨rtoRow, rtoRun, _, backoff⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    bR bM eR eM rowI now (Nat.le_of_lt hltI) (by rw [f10]; exact span_of_room a6)
    (by rw [f19]; exact a26.1) (by rw [f21]; exact h.rtt_min_floor.2)
    (by rw [f21]; exact a17) (by rw [f20]; exact a18)
    (by rw [f20]; exact a19) (by rw [f20]; exact a20)
  obtain ⟨cg, cb, _, mask, cwr, red, lossStart, lossEnd, _, resendAfter, _, maskKept, maskIw, bounded, hbackoffRto, rtoLower, rtoUpper, hshort, hnext, hretrans,
    lossWindow, zeroWindow, openWindow, resendValue, afterRto, coldSound⟩ :=
    ((backoff noR2AfterIdle).resolve_left (fun waiting => flight waiting.1)).2
  let zwp : Bool := !(decide (row.send.una = row.send.iss)) && (row.send.window == 0#u64)
  have ecnSame : rowI.agreed = row.agreed := (idleKept_more hk).2.1
  have probeSame : rtoProbe rowI = rtoProbe row := by
    unfold rtoProbe TcpLayerTier1.flightBeyondProbe TcpLayerTier1.probeOctets
    change ((!(decide (rowI.incarnation.send.una = rowI.incarnation.send.iss)) &&
        (rowI.incarnation.send.window == 0#u64)) && _) = _
    rw [show rowI.incarnation.send = row.incarnation.send from f10,
      show rowI.incarnation.retrans = row.incarnation.retrans from f7]
  have probeCases : ∀ {r : conn.Conn Bf Rn}, rtoProbe r = true ↔
      ((!(decide (r.send.una = r.send.iss)) && (r.send.window == 0#u64)) = true ∧
        TcpLayerTier1.flightBeyondProbe r.incarnation = false) := by
    intro r; simp [rtoProbe]
  have probeFalse : ∀ {r : conn.Conn Bf Rn}, rtoProbe r = false →
      (!(decide (r.send.una = r.send.iss)) && (r.send.window == 0#u64)) = false ∨
      ((!(decide (r.send.una = r.send.iss)) && (r.send.window == 0#u64)) = true ∧
        TcpLayerTier1.flightBeyondProbe r.incarnation = true) := by
    intro r h
    cases hz : (!(decide (r.send.una = r.send.iss)) && (r.send.window == 0#u64))
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      cases hb : TcpLayerTier1.flightBeyondProbe r.incarnation
      · exact absurd (probeCases.mpr ⟨hz, hb⟩) (by rw [h]; decide)
      · rfl
  obtain ⟨cwndAfter, repairAfter⟩ : CongestionBackoff row cg ∧ cg.repair = rowI.congestion.repair := by
    have values := congestion_backoff_values rowI cg cb (by rw [f19]; exact a26.1)
      (fun probe => by
        obtain ⟨hz, hb⟩ := probeCases.mp probe
        exact ⟨((zeroWindow hz).1 hb).1, ((zeroWindow hz).1 hb).2.1⟩)
      (fun probe => by
        rcases probeFalse probe with hz | ⟨hz, hb⟩
        · refine ⟨fun algo => ?_, fun algo => ?_⟩
          · obtain ⟨flight, _, size, run, _⟩ := (openWindow hz).2.2.1 algo
            exact ⟨flight, cg, size, run, by simp only [hz, Bool.false_eq_true, ↓reduceIte]⟩
          · obtain ⟨flight, _, size, run⟩ := (openWindow hz).2.2.2 algo
            exact ⟨flight, cg, size, run, by simp only [hz, Bool.false_eq_true, ↓reduceIte]⟩
        · refine ⟨fun algo => ?_, fun algo => ?_⟩
          · obtain ⟨flight, cut, _, size, run, hc, _⟩ := ((zeroWindow hz).2 hb).2.2.1 algo
            exact ⟨flight, cut, size, run, by simp only [hz, ↓reduceIte]; exact hc⟩
          · obtain ⟨flight, cut, _, size, run, hc⟩ := ((zeroWindow hz).2 hb).2.2.2 algo
            exact ⟨flight, cut, size, run, by simp only [hz, ↓reduceIte]; exact hc⟩)
    unfold CongestionBackoff at values ⊢
    refine ⟨?_, values.2⟩
    rw [probeSame] at values
    simpa only [f10, f19, settings, (idleKept_more hk).2.2.2.1] using values.1
  have cubicProbe : cb.epoch_active = true →
      (row.cc.cubic.epoch_active = true → row.settings.algorithm = .Cubic) →
      cb = row.cc.cubic ∧ rtoProbe row = true := by
    intro active known
    have oldCc : rowI.cc.cubic = row.cc.cubic := congrArg (·.cubic) (idleKept_more hk).2.2.1
    have renoKept : row.settings.algorithm = .Reno → cb = rowI.cc.cubic → False := by
      intro algorithm cc
      rw [cc, oldCc] at active
      have impossible : row.settings.algorithm = .Cubic := known active
      rw [algorithm] at impossible
      cases impossible
    have cubicReset : ∀ (fl : U64) (cut : congestion.Congestion) (r : Bool),
        congestion.cubic_timeout rowI.congestion rowI.cc.cubic fl rowI.send.max r = ok (cut, cb) →
        False := by
      intro fl cut r run
      unfold congestion.cubic_timeout at run
      obtain ⟨_, _, run⟩ := TcpLayerArrive.bind_ok_inv run
      obtain ⟨_, _, run⟩ := TcpLayerArrive.bind_ok_inv run
      obtain ⟨_, _, run⟩ := TcpLayerArrive.bind_ok_inv run
      obtain ⟨_, _, run⟩ := TcpLayerArrive.bind_ok_inv run
      have cc := (Prod.mk.inj (ok_inj run)).2
      rw [← cc] at active
      cases active
    cases probe : zwp
    · have openRun := openWindow (by simpa only [f10, zwp] using probe)
      cases algorithm : row.settings.algorithm
      · obtain ⟨_, _, _, _, cc⟩ := openRun.2.2.1
          (show rowI.settings.algorithm = .Reno by rw [settings, algorithm])
        exact (renoKept algorithm cc).elim
      · obtain ⟨_, _, _, run⟩ := openRun.2.2.2
          (show rowI.settings.algorithm = .Cubic by rw [settings, algorithm])
        exact (cubicReset _ _ _ run).elim
    · have hzI : (!(decide (rowI.send.una = rowI.send.iss)) && (rowI.send.window == 0#u64)) = true := by
        simpa only [f10, zwp] using probe
      cases hb : TcpLayerTier1.flightBeyondProbe rowI.incarnation
      · exact ⟨(((zeroWindow hzI).1 hb).2.2.1).trans oldCc, probeSame ▸ probeCases.mpr ⟨hzI, hb⟩⟩
      · have cutRun := (zeroWindow hzI).2 hb
        cases algorithm : row.settings.algorithm
        · obtain ⟨_, _, _, _, _, _, cc⟩ := cutRun.2.2.1
            (show rowI.settings.algorithm = .Reno by rw [settings, algorithm])
          exact (renoKept algorithm cc).elim
        · obtain ⟨_, _, _, _, run, _⟩ := cutRun.2.2.2
            (show rowI.settings.algorithm = .Cubic by rw [settings, algorithm])
          exact (cubicReset _ _ _ run).elim
  have congestionWf : CongestionWf cg cb := by
    obtain ⟨mss, _, recover, _⟩ := cwndAfter
    refine ⟨by rw [mss]; exact a26.1, ?_, ?_⟩ <;> rw [recover] <;> omega
  have coldSame : rowI.send_cold = row.send_cold := (idleKept_more hk).2.2.2.1
  have lossEndpoints :
      (row.congestion.recovery = .Fast →
        lossStart.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
        lossEnd.val = min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
      (row.congestion.recovery ≠ .Fast →
        lossStart = row.send_cold.prev_loss_start ∧ lossEnd = row.send_cold.prev_loss_end) := by
    simpa only [f10, f19, coldSame] using lossWindow
  have ecnFacts : rtoProbe rowI = false →
      (rowI.agreed.ecn = .On → cwr = true ∧ red = rowI.send.max) ∧
      (rowI.agreed.ecn = .Off → cwr = rowI.ecn.cwr_owed ∧ red = rowI.send.max) := by
    intro hp
    rcases probeFalse hp with hz | ⟨hz, hb⟩
    · exact ⟨(openWindow hz).1, (openWindow hz).2.1⟩
    · exact ⟨((zeroWindow hz).2 hb).1, ((zeroWindow hz).2 hb).2.1⟩
  have cwrAfter : cwr = (if rtoProbe row then row.ecn.cwr_owed else
      match row.agreed.ecn with | .Off => row.ecn.cwr_owed | .On => true) := by
    rw [← probeSame]
    cases hp : rtoProbe rowI with
    | true =>
      obtain ⟨hzI, hb⟩ := probeCases.mp hp
      exact ((zeroWindow hzI).1 hb).2.2.2.1.trans (congrArg (·.cwr_owed) f12)
    | false =>
      cases setting : row.agreed.ecn
      · exact ((ecnFacts hp).2 (by rw [ecnSame, setting])).1.trans (congrArg (·.cwr_owed) f12)
      · exact ((ecnFacts hp).1 (by rw [ecnSame, setting])).1
  have redAfter : red = row.send.max := by
    cases hp : rtoProbe rowI with
    | true =>
      obtain ⟨hzI, hb⟩ := probeCases.mp hp
      exact ((zeroWindow hzI).1 hb).2.2.2.2.trans (congrArg (·.max) f10)
    | false =>
      cases setting : row.agreed.ecn
      · exact ((ecnFacts hp).2 (by rw [ecnSame, setting])).2.trans (congrArg (·.max) f10)
      · exact ((ecnFacts hp).1 (by rw [ecnSame, setting])).2.trans (congrArg (·.max) f10)
  have rtoEq : row2 = rtoRow := ok_inj (hstep'.symm.trans rtoRun)
  have ackSettled : (at' = seq.FAR ∨ at' = row2.timers.ack) ∧
      (row2.ack_owed = true → a' = true) ∧
      (a' = true → row2.ack_owed = true ∨ row2.timers.ack ≠ seq.FAR) := by
    split at hack_s
    · rename_i due
      exact ⟨Or.inl hack_s.2, fun _ => hack_s.1, fun _ => Or.inr (fun far => by
        rw [far] at due
        exact (Nat.lt_irrefl _ due.2))⟩
    · exact ⟨Or.inr hack_s.2, fun owed => hack_s.1.trans owed,
        fun owed => Or.inl (hack_s.1.symm.trans owed)⟩
  have tailPersist : pt' = seq.FAR ∨ pt' = row2.timers.persist := by
    split at hpers_s
    · exact Or.inl hpers_s
    · exact Or.inr hpers_s
  have resendCases : resendAfter = .No ∨ (resendAfter = .First ∧ cg.recovery = .None) := by
    rw [resendValue]
    split
    · rename_i cond
      refine Or.inr ⟨rfl, ?_⟩
      have hz : (!(decide (rowI.send.una = rowI.send.iss)) && (rowI.send.window == 0#u64)) = true := by
        rw [Bool.and_eq_true]
        exact ⟨cond.2.1, by simp [cond.1]⟩
      cases hb : TcpLayerTier1.flightBeyondProbe rowI.incarnation
      · rw [((zeroWindow hz).1 hb).1]
      · cases algorithm : rowI.settings.algorithm
        · obtain ⟨_, _, _, _, _, hc, _⟩ := ((zeroWindow hz).2 hb).2.2.1 algorithm
          rw [hc]
        · obtain ⟨_, _, _, _, _, hc⟩ := ((zeroWindow hz).2 hb).2.2.2 algorithm
          rw [hc]
    · exact Or.inl rfl
  have sacked : ({ rowI.sacked with len := 0#usize, dropped := 0#u64 } : assemble.Runs Rn) =
      { row.sacked with len := 0#usize, dropped := 0#u64 } := by
    rw [(idleKept_more hk).2.2.2.2.1]
  have wakeEq : row1.timers.wake.val = min row1.timers.retransmit.val
      (min row1.timers.ack.val (min row1.timers.time_wait.val
        (min row1.timers.persist.val row1.timers.idle.val))) := by
    rw [hrow1]
    exact hwt
  have ackHandled : at' = row2.timers.ack ∨ a' = true := by
    split at hack_s
    · exact Or.inr hack_s.1
    · exact Or.inl hack_s.2
  obtain ⟨idleOwes, idleClock, idleGeneration, idleReset, idleMask, idleReports⟩ :
      rowI.owes = true ∧ rowI.now = now ∧ rowI.generation = row.generation ∧
      rowI.reset = row.reset ∧ rowI.cold_mask = row.cold_mask ∧ rowI.reports = row.reports := by
    rcases hk with rfl | ⟨_, prior, ka, ut, it, wt, alive, rfl, _⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases alive with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨idleDelay, idleChallenge, idleTxBase, idleTxMax⟩ := idle_preserves_slot_constants hk
  have reopenEq : rowI.reopen = row.reopen := (idleKept_more hk).2.2.2.2.2.2.2.2.1
  have idleIsn : rowI.isn = row.isn := by
    have kept := idleKept_isn hk
    exact kept
  have idleChosen : rowI.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by
    have kept := idleKept_isn_chosen_at hk
    exact kept
  have closeKept : (TcpLayerTopTimersTickReturnRows.r1Reports rowI).close = row.reports.close := by
    unfold TcpLayerTopTimersTickReturnRows.r1Reports
    cases r1 : rowI.retrans.r1_advised <;> cases enabled : rowI.settings.reports <;>
      simpa only [r1, enabled] using congrArg (·.close) idleReports
  have reportsKept : TcpLayerTopTimersTickReturnRows.r1Reports rowI =
      TcpLayerTopTimersTickReturnRows.r1Reports row := by
    unfold TcpLayerTopTimersTickReturnRows.r1Reports
    rw [idleReports, f7, settings]
  have deferred : (mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [← idleMask]
    exact maskKept
  obtain ⟨aliveBefore, aliveBound⟩ :
      row.keep_alive_from.val ≤ rowI.keep_alive_from.val ∧ rowI.keep_alive_from.val ≤ now.val := by
    have priorBound := a21.trans hle
    rcases hk with rfl | ⟨_, prior, ka, ut, it, wt, alive, rfl, _⟩
    · exact ⟨le_rfl, priorBound⟩
    rcases alive with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩
    · exact ⟨le_rfl, priorBound⟩
    · exact ⟨le_rfl, priorBound⟩
    exact ⟨priorBound, le_rfl⟩
  have idleFields : row1.keep_alive_from = rowI.keep_alive_from ∧
      row1.keep_alive_owed = rowI.keep_alive_owed ∧ row1.keep_alive_at = rowI.keep_alive_at ∧
      row1.user_timeout_at = rowI.user_timeout_at ∧ row1.timers.idle = rowI.timers.idle := by
    dsimp only at afterRto
    by_cases advice : RtoR1Due rowI now <;>
      unfold RtoR1Due at advice <;>
      dsimp only at advice <;>
      simp only [advice, ↓reduceIte] at afterRto <;>
      rw [hrow1, rtoEq, afterRto] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have limitedZero : (row.send_cold.limited_credit ≠ 0#u8 →
      (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0) →
      (TcpLayerTopTimersTickRto.clearLimitedTransmit rowI).send_cold.limited_credit = 0#u8 :=
    fun hl => TcpLayerTopTimersTickRto.clearLimitedTransmit_credit_zero rowI
      (by rw [idleMask, coldSame]; exact hl)
  have iwKept : (mask.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val) := by
    rw [← idleMask]
    exact maskIw
  have iwSent : (TcpLayerTopTimersTickRto.clearLimitedTransmit rowI).send_cold.iw_sent =
      row.send_cold.iw_sent := by
    unfold TcpLayerTopTimersTickRto.clearLimitedTransmit
    dsimp only
    rw [coldSame]
  refine ⟨finalEstimate, hft, rowI, row2, a', at', pt', wt', ⟨hk, idleFields⟩, hstep', hack_s, hpers_s, hwt, hrow1, ?_⟩
  have before := idle_preserves_backoff_parts hk hle hlt
  have after : row1.karn.active = false ∧
      row1.timers.retransmit.val = min (now.val + row1.rtt.rto.val) seq.FAR.val ∧
      row1.rtt.rto.val = min 60000 (2 * row.rtt.rto.val) ∧
      row1.rtt.short_syn_timeout =
        (row.rtt.short_syn_timeout || decide (row.send.una = row.send.iss)) ∧
      (row1.retrans.una_since = row.retrans.una_since ∧
        row1.retrans.retry_since = row.retrans.retry_since) ∧
      row1.retrans.probe_since = row.retrans.probe_since ∧
      (row1.retrans.r1_advised = true ↔ row.retrans.r1_advised = true ∨ RtoR1Due row now) ∧
      (row1.timers.ack = seq.FAR ∨ row1.timers.ack = row.timers.ack) ∧
      (row.ack_owed = true → row1.ack_owed = true) ∧
      (row1.ack_owed = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR) ∧
      row1.send.next = (if row.send.una = row.send.iss then row.send.iss else row.send.una) ∧
      rowI.keep_alive_from = row1.keep_alive_from ∧
      EcnBackoff row row1 ∧
      CongestionBackoff row row1.congestion ∧
      LossWindowBackoff row row1 ∧ BackoffHostFields row row1 now ∧ row1.owes = true ∧
      (row1.timers.ack = row.timers.ack ∨ row1.ack_owed = true) ∧
      ∀ part, part ∉ backoffChangedParts → part.Same rowI row1 := by
    dsimp only at afterRto
    by_cases advice : RtoR1Due rowI now
    · have oldAdvice : RtoR1Due row now := sameAdvice.mp advice
      unfold RtoR1Due at advice
      dsimp only at advice
      simp only [advice] at afterRto
      rw [rtoEq, afterRto] at ackSettled ackHandled tailPersist
      rw [hrow1, rtoEq, afterRto]
      refine ⟨rfl, hretrans, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, cwndAfter, ?_, ?_, idleOwes, ?_, ?_⟩
      · simpa only [f20] using hbackoffRto
      · simpa only [f20, f10] using hshort
      · exact ⟨congrArg (·.una_since) f7, congrArg (·.retry_since) f7⟩
      · exact congrArg (·.probe_since) f7
      · exact ⟨fun _ => Or.inr oldAdvice, fun _ => rfl⟩
      · exact ackSettled.1.imp id (fun timer => timer.trans f16)
      · exact fun owed => ackSettled.2.1 (f13.trans owed)
      · exact fun owed => (ackSettled.2.2 owed).imp (fun old => f13.symm.trans old)
          (fun finite far => finite (f16.trans far))
      · simpa only [f10, decide_eq_true_eq] using hnext
      · exact ⟨congrArg (·.ece_owed) f12, rfl, cwrAfter, redAfter⟩
      · exact ⟨congrArg (·.timer_resent_end) coldSame, lossEndpoints⟩
      · refine ⟨idleClock, idleGeneration, idleReset, deferred,
          by rw [afterRto] at coldSound; exact coldSound, ?_, fun impossible => (impossible oldAdvice).elim,
          bounded, rtoLower, rtoUpper, congestionWf, sacked,
          Or.inl (tailPersist.elim id id), ?_, timeWait, f21,
          closeKept, congrArg (·.r2_syn_ms) f7, idleDelay, idleChallenge, idleTxBase, idleTxMax, reopenEq, aliveBound, congrArg (·.ts_offset) coldSame, resendCases, expiryCount,
          congrArg (·.first_handoff) f7, idleIsn, idleChosen, cubicProbe, lkaI, limitedZero, iwKept, iwSent⟩
        · intro _
          refine ⟨?_, rfl⟩
          change TcpLayerTopTimersTickReturnRows.r1Reports rowI =
            TcpLayerTopTimersTickReturnRows.r1Reports row
          exact reportsKept
        · simpa only [hrow1, rtoEq, afterRto] using wakeEq
      · exact ackHandled.imp (fun timer => timer.trans f16) id
      intro part outside
      cases part
      case repair => exact repairAfter
      all_goals first
        | exact False.elim (outside (by decide))
        | simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
    · have oldAdvice : ¬ RtoR1Due row now := fun old => advice (sameAdvice.mpr old)
      unfold RtoR1Due at advice
      dsimp only at advice
      simp only [advice, ↓reduceIte] at afterRto
      rw [rtoEq, afterRto] at ackSettled ackHandled tailPersist
      rw [hrow1, rtoEq, afterRto]
      refine ⟨rfl, hretrans, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, cwndAfter, ?_, ?_, idleOwes, ?_, ?_⟩
      · simpa only [f20] using hbackoffRto
      · simpa only [f20, f10] using hshort
      · exact ⟨congrArg (·.una_since) f7, congrArg (·.retry_since) f7⟩
      · exact congrArg (·.probe_since) f7
      · simp [f7, oldAdvice]
      · exact ackSettled.1.imp id (fun timer => timer.trans f16)
      · exact fun owed => ackSettled.2.1 (f13.trans owed)
      · exact fun owed => (ackSettled.2.2 owed).imp (fun old => f13.symm.trans old)
          (fun finite far => finite (f16.trans far))
      · simpa only [f10, decide_eq_true_eq] using hnext
      · exact ⟨congrArg (·.ece_owed) f12, rfl, cwrAfter, redAfter⟩
      · exact ⟨congrArg (·.timer_resent_end) coldSame, lossEndpoints⟩
      · exact ⟨idleClock, idleGeneration, idleReset, deferred,
          by rw [afterRto] at coldSound; exact coldSound, fun impossible => (oldAdvice impossible).elim,
          fun _ => ⟨idleReports, congrArg (·.negative_advice_owed) f7⟩,
          bounded, rtoLower, rtoUpper, congestionWf, sacked,
          Or.inl (tailPersist.elim id id),
          by simpa only [hrow1, rtoEq, afterRto] using wakeEq, timeWait, f21,
          congrArg (·.close) idleReports, congrArg (·.r2_syn_ms) f7, idleDelay, idleChallenge,
          idleTxBase, idleTxMax, reopenEq, aliveBound, congrArg (·.ts_offset) coldSame, resendCases, expiryCount,
          congrArg (·.first_handoff) f7, idleIsn, idleChosen, cubicProbe, lkaI, limitedZero, iwKept, iwSent⟩
      · exact ackHandled.imp (fun timer => timer.trans f16) id
      intro part outside
      cases part
      case repair => exact repairAfter
      all_goals first
        | exact False.elim (outside (by decide))
        | simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
  obtain ⟨karn, deadline, rtoValue, shortSyn, unaSince, probeSince, advised, ackTimer, ackOwed,
    ackCause, next, aliveAfter, ecn, cwnd, loss, host, ready, ackHandled, frame⟩ := after
  exact ⟨karn, deadline, rtoValue, shortSyn, unaSince, probeSince, advised, ackTimer, ackOwed, ackCause, next,
    aliveAfter ▸ aliveBefore, ecn, cwnd, loss, host, ready, ackHandled, fun part outside =>
    part.same_trans (before part outside) (frame part outside)⟩


theorem tick_rto_shape
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cs l clk ro ao i row)
    (hnow : now = clk)
    (hbr : TickRtoBackoff row now)
    (hrun : output.Conn.tick bR bM eR eM row now = ok row1) :
    HasFourTuple row.state ∧
    ∃ (rowI r2 : conn.Conn Bf Rn) (a' : Bool) (at' pt' wt' : U64),
      (IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI now ∧
        row1.keep_alive_from = rowI.keep_alive_from ∧
        row1.keep_alive_owed = rowI.keep_alive_owed ∧
        row1.keep_alive_at = rowI.keep_alive_at ∧
        row1.user_timeout_at = rowI.user_timeout_at ∧
        row1.timers.idle = rowI.timers.idle) ∧
      output.Conn.retransmit_timeout bR bM eR eM rowI now = ok r2 ∧
      (if r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
       then a' = true ∧ at' = seq.FAR
       else a' = r2.ack_owed ∧ at' = r2.timers.ack) ∧
      (if (r2.timers.persist.val ≤ now.val ∧ r2.timers.persist.val < seq.FAR.val) ∧
          (r2.send_buffer.len.val - (r2.send.next.val - r2.send.una.val) = 0 ∨
           r2.send.max ≠ r2.send.una ∨
           r2.state = .SynSent ∨ r2.state = .SynReceived)
       then pt' = seq.FAR
       else pt' = r2.timers.persist) ∧
      wt'.val = min r2.timers.retransmit.val
        (min at'.val (min r2.timers.time_wait.val (min pt'.val r2.timers.idle.val))) ∧
      row1 = { r2 with
        incarnation.ack_owed := a',
        incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } } ∧
      row1.karn.active = false ∧
      row1.timers.retransmit.val = min (now.val + row1.rtt.rto.val) seq.FAR.val ∧
      row1.rtt.rto.val = min 60000 (2 * row.rtt.rto.val) ∧
      row1.rtt.short_syn_timeout =
        (row.rtt.short_syn_timeout || decide (row.send.una = row.send.iss)) ∧
      (row1.retrans.una_since = row.retrans.una_since ∧
        row1.retrans.retry_since = row.retrans.retry_since) ∧
      row1.retrans.probe_since = row.retrans.probe_since ∧
      (row1.retrans.r1_advised = true ↔ row.retrans.r1_advised = true ∨ RtoR1Due row now) ∧
      (row1.timers.ack = seq.FAR ∨ row1.timers.ack = row.timers.ack) ∧
      (row.ack_owed = true → row1.ack_owed = true) ∧
      (row1.ack_owed = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR) ∧
      row1.send.next = (if row.send.una = row.send.iss then row.send.iss else row.send.una) ∧
      row.keep_alive_from.val ≤ row1.keep_alive_from.val ∧
      EcnBackoff row row1 ∧
      CongestionBackoff row row1.congestion ∧
      LossWindowBackoff row row1 ∧ BackoffHostFields row row1 now ∧ row1.owes = true ∧
      (row1.timers.ack = row.timers.ack ∨ row1.ack_owed = true) ∧
      ∀ p, p ∉ backoffChangedParts → p.Same row row1 := by
  exact (tick_rto_shape_with_estimate bR bM eR eM h hnow hbr hrun).2

/-- A due timer without ECN hold executes the ordinary retransmission
handler after the nonclosing idle turn, even with no bytes in flight. -/
theorem tick_unheld_retransmit_shape
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn}
    (inv : SlotInv laws config key cs l now ro ao i row)
    (noTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row now)
    (wake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (idle : IdleNoClose row now)
    (retransmit : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (unheld : row.ecn.timer_hold = false)
    (run : output.Conn.tick bR bM eR eM row now = ok after) :
    HasFourTuple row.state ∧
    ∃ (idleRow rtoRow : conn.Conn Bf Rn) (ack : Bool) (ackAt persistAt wakeAt : U64),
      IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) idleRow now ∧
      output.Conn.retransmit_timeout bR bM eR eM idleRow now = ok rtoRow ∧
      (if rtoRow.timers.ack.val ≤ now.val ∧ rtoRow.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = rtoRow.ack_owed ∧ ackAt = rtoRow.timers.ack) ∧
      (if (rtoRow.timers.persist.val ≤ now.val ∧ rtoRow.timers.persist.val < seq.FAR.val) ∧
          (rtoRow.send_buffer.len.val - (rtoRow.send.next.val - rtoRow.send.una.val) = 0 ∨
           rtoRow.send.max ≠ rtoRow.send.una ∨
           rtoRow.state = .SynSent ∨ rtoRow.state = .SynReceived)
       then persistAt = seq.FAR
       else persistAt = rtoRow.timers.persist) ∧
      wakeAt.val = min rtoRow.timers.retransmit.val
        (min ackAt.val (min rtoRow.timers.time_wait.val (min persistAt.val rtoRow.timers.idle.val))) ∧
      after = { rtoRow with
        incarnation.ack_owed := ack,
        incarnation.timers := { rtoRow.timers with ack := ackAt, persist := persistAt, wake := wakeAt } } := by
  have closed := inv.slot_wf.closed
  have listening := inv.slot_wf.listener
  have connected := inv.slot_wf.connected
  have four : HasFourTuple row.state := by
    have armed : row.timers.wake ≠ seq.FAR := fun far => by
      rw [far] at wake
      exact (Nat.lt_irrefl _) wake.2
    cases state : row.state with
    | Closed => exact (armed (closed state).2.1).elim
    | Listen => exact (armed (listening state).1).elim
    | _ => trivial
  obtain ⟨cycle, iss, _, _, _, flight, _, _, _, _, _, _, _, _, _, _, cfg,
    bounded, floor, cap, _, _, _, _, _, cwnd, _⟩ := connected four
  have rowClock : (if row.now.val < now.val then now else row.now) = now := by
    have order := inv.row_now_le
    split
    · rfl
    · exact UScalar.eq_of_val_eq (by omega)
  have idleWf : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off → row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧ row.user_timeout_at.val = userTimeoutDeadline row) := by
    obtain ⟨exactAt, _, off, on, -⟩ := inv.idle_deadlines_exact
    exact ⟨exactAt, fun w => ⟨(off w).1, (off w).2.1⟩, on⟩
  have spec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now (fun _ => iss)
    (by omega) (span_of_room flight) cwnd.1 inv.rtt_min_floor.2 cfg bounded floor cap idleWf
  dsimp only at spec
  rw [rowClock] at spec
  obtain ⟨out, observed, _, _, wakeRun⟩ := spec
  rw [run] at observed
  obtain rfl := ok_inj observed
  obtain ⟨didClose, idleRow, idleRun, _, finish⟩ := wakeRun ⟨wake, noTw⟩
  obtain ⟨keptRow, keptRun⟩ := idle_due_kept_of bR bM eR eM
    ({ row with now := now, owes := true } : conn.Conn Bf Rn) now
    (fun _ => iss) idleWf ⟨idle.1, fun far => idle.2 far⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (idleRun.symm.trans keptRun))
  obtain ⟨kept, _⟩ := idle_due_kept bR bM eR eM
    ({ row with now := now, owes := true } : conn.Conn Bf Rn) idleRow now
    (fun _ => iss) idleWf keptRun
  have idleFields := idleKept_fields kept
  have ecn := idleFields.ecn
  have timer := idleFields.timers_retransmit
  obtain ⟨rtoRow, selected, ack, ackAt, persistAt, wakeAt, tail⟩ := finish rfl
  have ready : idleRow.timers.retransmit.val ≤ now.val ∧ idleRow.timers.retransmit.val < seq.FAR.val := by
    rw [timer]; exact retransmit
  have noHold : idleRow.ecn.timer_hold = false := by rw [ecn]; exact unheld
  have ordinary : output.Conn.retransmit_timeout bR bM eR eM idleRow now = ok rtoRow := by
    simpa only [ready, noHold, Bool.and_false, Bool.false_eq_true, and_self, ↓reduceIte] using selected
  exact ⟨four, idleRow, rtoRow, ack, ackAt, persistAt, wakeAt, kept, ordinary, tail⟩


open scoped Classical in
/-- On the waiting path below R2, the actual retransmission handler keeps
the send state and handoff clock. It writes the counted expiry and backs off
the retransmission deadline without changing congestion or Karn state. -/
theorem retransmit_waiting_fields
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (row after : conn.Conn Bf Rn) (now : U64)
    (empty : row.send.max = row.send.una) (belowR2 : ¬ RtoR2Hit row now)
    (mss : row.congestion.mss.val ≤ 65535)
    (cfg : row.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 })
    (valid : (RttProofs.config row.rtt_config).Valid) (bounded : (RttProofs.tcp row.rtt).Bounded)
    (floor : 1000 ≤ row.rtt.rto.val) (cap : row.rtt.rto.val ≤ 60000)
    (run : output.Conn.retransmit_timeout bR bM eR eM row now = ok after) :
    after.state = row.state ∧ after.send = row.send ∧
    after.congestion = { row.congestion with recover := row.send.una } ∧
    after.cc = row.cc ∧ after.karn = row.karn ∧ after.settings = row.settings ∧
    after.retrans.first_handoff = row.retrans.first_handoff ∧
    after.retrans.una_since = row.retrans.una_since ∧
    after.retrans.probe_since = row.retrans.probe_since ∧
    after.retrans.retransmissions = rtoExpiryCount row ∧
    (after.retrans.r1_advised = true ↔ row.retrans.r1_advised = true ∨ RtoR1Due row now) ∧
    after.reports = (if RtoR1Due row now then
      TcpLayerTopTimersTickReturnRows.r1Reports row else row.reports) ∧
    (RttProofs.tcp after.rtt).Bounded ∧
    after.rtt.rto.val = min 60000 (2 * row.rtt.rto.val) ∧
    after.rtt.short_syn_timeout = (row.rtt.short_syn_timeout || decide (row.send.una = row.send.iss)) ∧
    after.timers.retransmit.val = min (now.val + after.rtt.rto.val) seq.FAR.val := by
  obtain ⟨out, expected, _, branch⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    bR bM eR eM row now (by rw [empty]) (by rw [empty, Nat.sub_self]; decide)
    mss cfg valid bounded floor cap
  obtain rfl := ok_inj (expected.symm.trans run)
  have wait := (branch belowR2).resolve_right (fun wire => wire.1 empty)
  dsimp only at wait
  by_cases due : RtoR1Due row now
  · have due' := due
    unfold RtoR1Due at due'
    dsimp only at due'
    rw [ite_eq_left due'] at wait
    obtain ⟨_, rtt, deadline, wf, doubled, _, _, short, rearm, shape⟩ := wait
    rcases shape with ⟨_, shape⟩ | ⟨_, _, _, _, _, _, _, _, shape⟩ <;>
      rw [shape] <;>
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨fun _ => Or.inr due, fun _ => rfl⟩, ?_, wf, doubled, short, rearm⟩ <;>
      rw [ite_eq_left due] <;>
      change (match row.retrans.r1_advised, row.settings.reports with
        | false, .On => { row.reports with r1 := true, pending := true }
        | _, _ => row.reports) = TcpLayerTopTimersTickReturnRows.r1Reports row <;>
      unfold TcpLayerTopTimersTickReturnRows.r1Reports <;>
      cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl
  · have due' := due
    unfold RtoR1Due at due'
    dsimp only at due'
    rw [ite_eq_right due'] at wait
    obtain ⟨_, rtt, deadline, wf, doubled, _, _, short, rearm, shape⟩ := wait
    rcases shape with ⟨_, shape⟩ | ⟨_, _, _, _, _, _, _, _, shape⟩ <;>
      rw [shape] <;>
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨Or.inl, fun advice => advice.elim id (fun impossible => (due impossible).elim)⟩,
        ?_, wf, doubled, short, rearm⟩ <;>
      rw [ite_eq_right due]


end

#print axioms idleKept_more
#print axioms rtoR2Hit_idleKept
#print axioms tick_rto_shape_with_estimate
#print axioms tick_rto_shape
#print axioms tick_unheld_retransmit_shape
#print axioms retransmit_waiting_fields

end TcpLayerTopTimersTickRtoShape
