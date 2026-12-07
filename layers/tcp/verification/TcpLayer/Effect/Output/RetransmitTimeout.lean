import FictionetLayerTcp.Groups.output_Conn_backoff_waiting_first
import Library

/-! # `Conn::retransmit_timeout`, the one place proofs read it

`retransmit_timeout` clears limited-transmit cold state, checks the active
retry or zero-window probe deadline against `R1` and `R2`, and then either:
- restores TIME-WAIT (`restore_time_wait_at`) when `R2` expires on a
  `SynReceived` row reopened from TIME-WAIT with a saved incarnation;
- returns a passively opened `SynReceived` row to `Listen` (`listen_again`)
  when `R2` expires without restoring TIME-WAIT;
- clears all four queues and aborts the connection (`close_row`) when `R2`
  expires otherwise;
- backs off a deferred first transmission (`backoff_waiting_first`) when no
  data is in flight; or
- clears `sacked`, records the previous-loss span on fast recovery, updates
  congestion/ECN state (zero-window probe below `flight_beyond_probe`, Reno, or
  Cubic), refreshes the cold mask, expires RTT, rewinds `send.next` to `iss` or
  `una`, sets `resend`, and schedules the next retransmit deadline from `rto_ms`.

`retransmit_timeout_effect` states all five outcomes as
`RetransmitTimeoutRun`. This is the only file that unfolds
`output.Conn.retransmit_timeout`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether `self` is synchronized with a zero send window. -/
def retransZeroWindow (self : conn.Conn B E) : Bool :=
  (¬ (self.incarnation.send.una = self.incarnation.send.iss)) &&
    (self.incarnation.send.window = 0#u64)

/-- Timer anchor (`probe_since` or `retry_since`) read by `retransmit_timeout`. -/
def retransSince (self : conn.Conn B E) : U64 :=
  if retransZeroWindow self then self.incarnation.retrans.probe_since
  else self.incarnation.retrans.retry_since

/-- R2 threshold (`r2_syn_ms` while at ISS, `r2_ms` once synchronized). -/
def retransR2Ms (self : conn.Conn B E) : U64 :=
  if self.incarnation.send.una = self.incarnation.send.iss
  then self.incarnation.retrans.r2_syn_ms
  else self.settings.r2_ms

/-- Whether `probe_answered` is `.Yes`. -/
def retransProbeAnswered (self : conn.Conn B E) : Bool :=
  match self.incarnation.probe_answered with
  | .No => false
  | .Yes => true

/-- Whether `self` is in `SynReceived`. -/
def retransIsSynReceived (self : conn.Conn B E) : Bool :=
  match self.incarnation.state with
  | .SynReceived => true
  | _ => false

/-- Whether `r` is `congestion.Recovery.Fast`. -/
private def retransIsFast (r : congestion.Recovery) : Bool :=
  match r with
  | .Fast => true
  | _ => false

/-- Whether `self` was passively opened. -/
private def retransIsPassive (self : conn.Conn B E) : Bool :=
  match self.incarnation.opened with
  | .Active => false
  | .Passive => true

/-- Whether this timeout advances the retransmission count. -/
def retransCounts (self : conn.Conn B E) : Bool :=
  (retransSince self < seq.FAR) &&
    (¬ (retransZeroWindow self && retransProbeAnswered self))

/-- Updated retransmission count after this timeout. -/
def retransCount (self : conn.Conn B E) : U8 :=
  if retransCounts self
  then core.num.U8.saturating_add self.incarnation.retrans.retransmissions 1#u8
  else self.incarnation.retrans.retransmissions

/-- Whether the R1 threshold has been reached on this timeout. -/
def retransR1Reached (self : conn.Conn B E) : Bool :=
  ((retransSince self < seq.FAR) && (retransCount self >= conn.R1_RETRANSMISSIONS)) &&
    (¬ (retransZeroWindow self && retransProbeAnswered self))

/-- Cold mask after the R1 check. -/
def retransColdMask (self : conn.Conn B E) : U8 :=
  if retransR1Reached self && !self.incarnation.retrans.r1_advised
  then self.incarnation.cold_mask ||| conn.COLD_RX
  else self.incarnation.cold_mask

/-- `r1_advised` after the R1 check. -/
def retransR1Advised (self : conn.Conn B E) : Bool :=
  if retransR1Reached self then true else self.incarnation.retrans.r1_advised

/-- `negative_advice_owed` after the R1 check. -/
def retransNegativeAdvice (self : conn.Conn B E) : Bool :=
  if retransR1Reached self then true else self.incarnation.retrans.negative_advice_owed

/-- Reports after the R1 check. -/
def retransReports (self : conn.Conn B E) : conn.Reports :=
  if retransR1Reached self && !self.incarnation.retrans.r1_advised &&
      (match self.settings.reports with | .Off => false | .On => true)
  then { self.reports with r1 := true, pending := true }
  else self.reports

/-- Row after updating retransmission count, cold mask, R1 advice, and reports. -/
abbrev retransAged (self : conn.Conn B E) : conn.Conn B E :=
  { self with
    incarnation := { self.incarnation with
      cold_mask := retransColdMask self,
      retrans := { self.incarnation.retrans with
        retransmissions := retransCount self,
        r1_advised := retransR1Advised self,
        negative_advice_owed := retransNegativeAdvice self } },
    reports := retransReports self }

/-- Whether R2 has expired on this timeout. -/
def retransR2Expired (self : conn.Conn B E) (elapsed : U64) : Bool :=
  ((((retransSince self < seq.FAR) && (retransCount self > conn.R1_RETRANSMISSIONS)) &&
    (retransR2Ms self < seq.FAR)) && (elapsed >= retransR2Ms self)) &&
    (¬ (retransZeroWindow self && retransProbeAnswered self))

/-- `ecn.cwr_owed` after an active retransmit timeout outside zero-window probe mode. -/
def retransCwrOwed (self : conn.Conn B E) : Bool :=
  match self.incarnation.agreed.ecn with
  | .Off => self.incarnation.ecn.cwr_owed
  | .On => true

/-- `send.next` chosen after `refresh_cold_mask` (`iss` while at ISS, `una` once synchronized). -/
def retransNextSeq (self1 self2 : conn.Conn B E) : U64 :=
  if self1.incarnation.send.una = self1.incarnation.send.iss
  then self2.incarnation.send.iss
  else self2.incarnation.send.una

/-- `resend` flag chosen in the active retransmit arm. -/
def retransResend (self1 : conn.Conn B E) (unsent : U64) : conn.Resend :=
  if retransZeroWindow self1 && (unsent > 0#u64) then .First else .No

/-- Incarnation passed to `flight_beyond_probe` in the active retransmit arm. -/
abbrev retransPreProbeIncarnation (self : conn.Conn B E)
    (prevLossStart prevLossEnd : U64) : conn.Incarnation :=
  { self.incarnation with
    cold_mask := retransColdMask self,
    retrans := { self.incarnation.retrans with
      retransmissions := retransCount self, r1_advised := retransR1Advised self,
      negative_advice_owed := retransNegativeAdvice self },
    karn := { self.incarnation.karn with active := false },
    ecn := { self.incarnation.ecn with
      reduced_until := self.incarnation.send.max, timer_hold := false },
    send_cold := { self.incarnation.send_cold with
      prev_loss_start := prevLossStart, prev_loss_end := prevLossEnd,
      sack_resent := 0#u64, ep_seg_budget := 0#u64, ep_seg_sent := 0#u64 } }

/-- Row passed to `refresh_cold_mask` in the active retransmit arm. -/
abbrev retransPreRefresh (self : conn.Conn B E) (sackedCleared : assemble.Runs E)
    (prevLossStart prevLossEnd : U64) (cg : congestion.Congestion) (cwrOwed : Bool)
    (cc : conn.Cc) : conn.Conn B E :=
  { self with
    incarnation := { self.incarnation with
      cold_mask := retransColdMask self,
      congestion := cg,
      retrans := { self.incarnation.retrans with
        retransmissions := retransCount self, r1_advised := retransR1Advised self,
        negative_advice_owed := retransNegativeAdvice self },
      karn := { self.incarnation.karn with active := false },
      ecn := { self.incarnation.ecn with
        cwr_owed := cwrOwed, reduced_until := self.incarnation.send.max, timer_hold := false },
      send_cold := { self.incarnation.send_cold with
        prev_loss_start := prevLossStart, prev_loss_end := prevLossEnd,
        sack_resent := 0#u64, ep_seg_budget := 0#u64, ep_seg_sent := 0#u64 },
      cc := cc },
    reports := retransReports self,
    sacked := sackedCleared }

/-- Row passed to `unsent` after `refresh_cold_mask` and `rtt.Tcp.expire`. -/
abbrev retransPreUnsent (self2 : conn.Conn B E) (nextSeq : U64)
    (t : fictionet_core.rtt.Tcp) : conn.Conn B E :=
  { self2 with incarnation := { self2.incarnation with
    send := { self2.incarnation.send with next := nextSeq }, rtt := t } }

/-- Row passed to `rto_ms` in the active retransmit arm. -/
abbrev retransPreRto (self2 : conn.Conn B E) (resend : conn.Resend) (nextSeq : U64)
    (t : fictionet_core.rtt.Tcp) : conn.Conn B E :=
  { self2 with incarnation := { self2.incarnation with
    resend := resend, timers := { self2.incarnation.timers with persist := seq.FAR },
    send := { self2.incarnation.send with next := nextSeq }, rtt := t } }

/-- Final row returned by the active retransmit arm. -/
abbrev retransArmed (self2 : conn.Conn B E) (now : U64) (resend : conn.Resend)
    (nextSeq : U64) (t : fictionet_core.rtt.Tcp) (rto : U64) : conn.Conn B E :=
  { self2 with incarnation := { self2.incarnation with
    resend := resend,
    timers := { self2.incarnation.timers with
      retransmit := core.num.U64.saturating_add now rto, persist := seq.FAR },
    send := { self2.incarnation.send with next := nextSeq }, rtt := t } }

/-- Previous-loss window recorded on an active retransmit timeout. -/
inductive RetransLossSpan (self1 : conn.Conn B E) : U64 × U64 → Prop
  | fast {span : U64}
      (fast_rec : self1.incarnation.congestion.recovery = .Fast)
      (span_ok : seq.max64 self1.incarnation.send_cold.loss_flight 1#u64 = ok span) :
      RetransLossSpan self1
        (core.num.U64.saturating_add self1.incarnation.congestion.recover 1#u64,
          core.num.U64.saturating_add self1.incarnation.send.max span)
  | other
      (not_fast : self1.incarnation.congestion.recovery ≠ .Fast) :
      RetransLossSpan self1
        (self1.incarnation.send_cold.prev_loss_start,
          self1.incarnation.send_cold.prev_loss_end)

/-- `RetransLossSpan` is deterministic. -/
theorem RetransLossSpan.det {self1 : conn.Conn B E} {r1 r2 : U64 × U64}
    (h1 : RetransLossSpan self1 r1) (h2 : RetransLossSpan self1 r2) : r1 = r2 := by
  match h1, h2 with
  | .fast (span_ok := hs1) .., .fast (span_ok := hs2) .. =>
    rw [hs1, Result.ok.injEq] at hs2; subst hs2; rfl
  | .fast (fast_rec := hf) .., .other (not_fast := hnf)
  | .other (not_fast := hnf), .fast (fast_rec := hf) .. =>
    exact absurd hf hnf
  | .other .., .other .. => rfl

/-- Congestion, CWR-owed, and algorithm state after an active retransmit timeout. -/
inductive RetransTimeoutCongestion (self1 : conn.Conn B E) (beyondProbe : Bool) :
    congestion.Congestion × Bool × conn.Cc → Prop
  | zero_window_probe {recover : U64}
      (zero_win : retransZeroWindow self1 = true)
      (not_beyond : beyondProbe = false)
      (recover_ok : seq.sub0 self1.incarnation.send.max 1#u64 = ok recover) :
      RetransTimeoutCongestion self1 beyondProbe
        ({ self1.incarnation.congestion with
            duplicate_acks := 0#u64, recovery := .None, recover := recover },
          self1.incarnation.ecn.cwr_owed, self1.incarnation.cc)
  | reno {flight : U64} {cg0 : congestion.Congestion}
      (not_probe : (retransZeroWindow self1 && !beyondProbe) = false)
      (alg : self1.settings.algorithm = .Reno)
      (flight_ok : congestion.flight self1.incarnation.send.una self1.incarnation.send.max = ok flight)
      (timeout_ok : congestion.timeout self1.incarnation.congestion flight
        self1.incarnation.send.max
        (self1.incarnation.send.una < self1.incarnation.send_cold.timer_resent_end) = ok cg0) :
      RetransTimeoutCongestion self1 beyondProbe
        ((if retransZeroWindow self1 then { cg0 with recovery := .None } else cg0),
          retransCwrOwed self1, self1.incarnation.cc)
  | cubic {flight : U64} {cg0 : congestion.Congestion} {cb : congestion.Cubic}
      (not_probe : (retransZeroWindow self1 && !beyondProbe) = false)
      (alg : self1.settings.algorithm = .Cubic)
      (flight_ok : congestion.flight self1.incarnation.send.una self1.incarnation.send.max = ok flight)
      (timeout_ok : congestion.cubic_timeout self1.incarnation.congestion
        self1.incarnation.cc.cubic flight self1.incarnation.send.max
        (self1.incarnation.send.una < self1.incarnation.send_cold.timer_resent_end) = ok (cg0, cb)) :
      RetransTimeoutCongestion self1 beyondProbe
        ((if retransZeroWindow self1 then { cg0 with recovery := .None } else cg0),
          retransCwrOwed self1, { cubic := cb })

/-- `RetransTimeoutCongestion` is deterministic. -/
theorem RetransTimeoutCongestion.det {self1 : conn.Conn B E} {beyondProbe : Bool}
    {r1 r2 : congestion.Congestion × Bool × conn.Cc}
    (h1 : RetransTimeoutCongestion self1 beyondProbe r1)
    (h2 : RetransTimeoutCongestion self1 beyondProbe r2) : r1 = r2 := by
  match h1, h2 with
  | .zero_window_probe (recover_ok := hr1) .., .zero_window_probe (recover_ok := hr2) .. =>
    rw [hr1, Result.ok.injEq] at hr2; subst hr2; rfl
  | .zero_window_probe (zero_win := hzw) (not_beyond := hnb) .., .reno (not_probe := hnp) ..
  | .zero_window_probe (zero_win := hzw) (not_beyond := hnb) .., .cubic (not_probe := hnp) ..
  | .reno (not_probe := hnp) .., .zero_window_probe (zero_win := hzw) (not_beyond := hnb) ..
  | .cubic (not_probe := hnp) .., .zero_window_probe (zero_win := hzw) (not_beyond := hnb) .. =>
    simp [hzw, hnb] at hnp
  | .reno (flight_ok := hf1) (timeout_ok := ht1) ..,
    .reno (flight_ok := hf2) (timeout_ok := ht2) .. =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rw [ht1, Result.ok.injEq] at ht2; subst ht2
    rfl
  | .reno (alg := ha1) .., .cubic (alg := ha2) ..
  | .cubic (alg := ha2) .., .reno (alg := ha1) .. =>
    rw [ha1] at ha2; cases ha2
  | .cubic (flight_ok := hf1) (timeout_ok := ht1) ..,
    .cubic (flight_ok := hf2) (timeout_ok := ht2) .. =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rw [ht1, Result.ok.injEq, Prod.mk.injEq] at ht2
    obtain ⟨rfl, rfl⟩ := ht2
    rfl

/-- What a run of `retransmit_timeout` answers. -/
inductive RetransmitTimeoutRun (self : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  | restore_time_wait {self1 out : conn.Conn B E} {elapsed : U64}
      (clear_ok : conn.Conn.clear_limited_transmit iR iM eR eM self = ok self1)
      (elapsed_ok : seq.sub0 now (retransSince self1) = ok elapsed)
      (r2_expired : retransR2Expired self1 elapsed = true)
      (syn_recv : self1.incarnation.state = .SynReceived)
      (from_tw : self1.reopen.from_tw = true)
      (has_saved : conn.ReopenState.has_saved self1.reopen = ok true)
      (restore_ok : arrive.Conn.restore_time_wait_at iR iM eR eM (retransAged self1) now = ok out) :
      RetransmitTimeoutRun self now out
  | listen_again {self1 out : conn.Conn B E} {elapsed : U64} {hasSaved : Bool}
      (clear_ok : conn.Conn.clear_limited_transmit iR iM eR eM self = ok self1)
      (elapsed_ok : seq.sub0 now (retransSince self1) = ok elapsed)
      (r2_expired : retransR2Expired self1 elapsed = true)
      (has_saved : conn.ReopenState.has_saved self1.reopen = ok hasSaved)
      (not_restore : (self1.reopen.from_tw && hasSaved) = false)
      (syn_recv : self1.incarnation.state = .SynReceived)
      (passive : self1.incarnation.opened = .Passive)
      (listen_ok : arrive.Conn.listen_again iR iM eR eM (retransAged self1) = ok out) :
      RetransmitTimeoutRun self now out
  | abort_close {self1 out : conn.Conn B E} {elapsed : U64} {hasSaved : Bool}
      {sendCleared recvCleared : ring.Ring B} {earlyCleared sackedCleared : assemble.Runs E}
      (clear_ok : conn.Conn.clear_limited_transmit iR iM eR eM self = ok self1)
      (elapsed_ok : seq.sub0 now (retransSince self1) = ok elapsed)
      (r2_expired : retransR2Expired self1 elapsed = true)
      (has_saved : conn.ReopenState.has_saved self1.reopen = ok hasSaved)
      (not_restore : ((retransIsSynReceived self1 && self1.reopen.from_tw) && hasSaved) = false)
      (not_listen : (retransIsSynReceived self1 &&
        (match self1.incarnation.opened with | .Active => false | .Passive => true)) = false)
      (clear_send : ring.Ring.clear iR iM self1.send_buffer = ok sendCleared)
      (clear_recv : ring.Ring.clear iR iM self1.recv_buffer = ok recvCleared)
      (clear_early : assemble.Runs.clear eR eM self1.early = ok earlyCleared)
      (clear_sacked : assemble.Runs.clear eR eM self1.sacked = ok sackedCleared)
      (close_ok : arrive.Conn.close_row iR iM eR eM
        { retransAged self1 with
          reports := { retransReports self1 with close := .Aborted, pending := true },
          sacked := sackedCleared,
          send_buffer := sendCleared,
          recv_buffer := recvCleared,
          early := earlyCleared } = ok out) :
      RetransmitTimeoutRun self now out
  | backoff_waiting_first {self1 out : conn.Conn B E} {elapsed : U64}
      (clear_ok : conn.Conn.clear_limited_transmit iR iM eR eM self = ok self1)
      (elapsed_ok : seq.sub0 now (retransSince self1) = ok elapsed)
      (r2_active : retransR2Expired self1 elapsed = false)
      (no_flight : self1.incarnation.send.max = self1.incarnation.send.una)
      (backoff_ok : output.Conn.backoff_waiting_first iR iM eR eM (retransAged self1) now
        (decide (self1.incarnation.send.una = self1.incarnation.send.iss)) = ok out) :
      RetransmitTimeoutRun self now out
  | retransmit {self1 self2 : conn.Conn B E} {elapsed prevLossStart prevLossEnd unsent rto : U64}
      {sackedCleared : assemble.Runs E} {beyondProbe cwrOwed : Bool}
      {cg : congestion.Congestion} {cc : conn.Cc} {t : fictionet_core.rtt.Tcp}
      (clear_ok : conn.Conn.clear_limited_transmit iR iM eR eM self = ok self1)
      (elapsed_ok : seq.sub0 now (retransSince self1) = ok elapsed)
      (r2_active : retransR2Expired self1 elapsed = false)
      (has_flight : self1.incarnation.send.max ≠ self1.incarnation.send.una)
      (clear_sacked : assemble.Runs.clear eR eM self1.sacked = ok sackedCleared)
      (span_run : RetransLossSpan self1 (prevLossStart, prevLossEnd))
      (beyond_ok : conn.Incarnation.flight_beyond_probe
        (retransPreProbeIncarnation self1 prevLossStart prevLossEnd) = ok beyondProbe)
      (cong_run : RetransTimeoutCongestion self1 beyondProbe (cg, cwrOwed, cc))
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (retransPreRefresh self1 sackedCleared prevLossStart prevLossEnd cg cwrOwed cc) =
        ok self2)
      (expire_ok : fictionet_core.rtt.Tcp.expire self2.incarnation.rtt_config self2.incarnation.rtt
        (decide (self1.incarnation.send.una = self1.incarnation.send.iss)) = ok t)
      (unsent_ok : conn.Conn.unsent iR iM eR eM
        (retransPreUnsent self2 (retransNextSeq self1 self2) t) = ok unsent)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM
        (retransPreRto self2 (retransResend self1 unsent) (retransNextSeq self1 self2) t) = ok rto) :
      RetransmitTimeoutRun self now
        (retransArmed self2 now (retransResend self1 unsent) (retransNextSeq self1 self2) t rto)

private theorem since_step_eq (self1 : conn.Conn B E) :
    (if (¬ (self1.incarnation.send.una = self1.incarnation.send.iss)) &&
        (self1.incarnation.send.window = 0#u64)
      then ok self1.incarnation.retrans.probe_since
      else ok self1.incarnation.retrans.retry_since) = ok (retransSince self1) := by
  unfold retransSince retransZeroWindow
  split <;> rfl

private theorem r2_step_eq (self1 : conn.Conn B E) :
    (if self1.incarnation.send.una = self1.incarnation.send.iss
      then ok (self1.settings, self1.incarnation.retrans.r2_syn_ms)
      else ok (self1.settings, self1.settings.r2_ms)) =
      ok (self1.settings, retransR2Ms self1) := by
  unfold retransR2Ms
  split <;> rfl

private theorem is_syn_received_eq_true {self1 : conn.Conn B E} :
    retransIsSynReceived self1 = true ↔ self1.incarnation.state = .SynReceived := by
  unfold retransIsSynReceived
  cases self1.incarnation.state <;> simp

private theorem agreed_with_ecn_eq (a : conn.Agreed) (e : conn.Ecn) (h : a.ecn = e) :
    { a with ecn := e } = a := by
  rw [← h]

private theorem probe_guard_eq (self1 : conn.Conn B E) (beyondProbe : Bool) :
    (((¬ (self1.incarnation.send.una = self1.incarnation.send.iss)) &&
        (self1.incarnation.send.window = 0#u64)) && (¬ beyondProbe)) =
      (retransZeroWindow self1 && !beyondProbe) := by
  unfold retransZeroWindow
  cases beyondProbe <;> rfl

private theorem cwr_if_eq (self1 : conn.Conn B E) :
    (if (match self1.incarnation.agreed.ecn with | .Off => false | .On => true)
      then ok true else ok self1.incarnation.ecn.cwr_owed) = ok (retransCwrOwed self1) := by
  unfold retransCwrOwed
  cases self1.incarnation.agreed.ecn <;> rfl

private theorem zero_win_recovery_step_eq (self1 : conn.Conn B E) (c2 : congestion.Congestion) :
    (if (¬ (self1.incarnation.send.una = self1.incarnation.send.iss)) &&
        (self1.incarnation.send.window = 0#u64)
      then ok { c2 with recovery := congestion.Recovery.None }
      else ok c2) =
      ok (if retransZeroWindow self1 then { c2 with recovery := .None } else c2) := by
  unfold retransZeroWindow
  split <;> rfl

private theorem next_seq_step_eq (self1 self2 : conn.Conn B E) :
    (if self1.incarnation.send.una = self1.incarnation.send.iss
      then ok self2.incarnation.send.iss
      else ok self2.incarnation.send.una) = ok (retransNextSeq self1 self2) := by
  unfold retransNextSeq
  split <;> rfl

private theorem resend_step_eq (self1 : conn.Conn B E) (unsent : U64) :
    (if ((¬ (self1.incarnation.send.una = self1.incarnation.send.iss)) &&
        (self1.incarnation.send.window = 0#u64)) && (unsent > 0#u64)
      then ok conn.Resend.First
      else ok conn.Resend.No) = ok (retransResend self1 unsent) := by
  unfold retransResend retransZeroWindow
  split <;> rfl

private def spanStep (self1 : conn.Conn B E) : Result (U64 × U64) :=
  if retransIsFast self1.incarnation.congestion.recovery then do
    let i4 ← lift (core.num.U64.saturating_add self1.incarnation.congestion.recover 1#u64)
    let span ← seq.max64 self1.incarnation.send_cold.loss_flight 1#u64
    let i5 ← lift (core.num.U64.saturating_add self1.incarnation.send.max span)
    ok (i4, i5)
  else
    ok (self1.incarnation.send_cold.prev_loss_start,
      self1.incarnation.send_cold.prev_loss_end)

private def congStep (self1 : conn.Conn B E) (beyondProbe : Bool) :
    Result (conn.Agreed × congestion.Congestion × Bool × conn.Cc × conn.Settings) :=
  if ((¬ (self1.incarnation.send.una = self1.incarnation.send.iss)) &&
      (self1.incarnation.send.window = 0#u64)) && (¬ beyondProbe) then do
    let i4 ← seq.sub0 self1.incarnation.send.max 1#u64
    ok (self1.incarnation.agreed,
      { self1.incarnation.congestion with
        duplicate_acks := 0#u64,
        recovery := congestion.Recovery.None,
        recover := i4 },
      self1.incarnation.ecn.cwr_owed, self1.incarnation.cc, self1.settings)
  else do
    let (e, b6) ←
      match self1.incarnation.agreed.ecn with
      | conn.Ecn.Off => ok (conn.Ecn.Off, false)
      | conn.Ecn.On => ok (conn.Ecn.On, true)
    let b7 ← if b6 then ok true else ok self1.incarnation.ecn.cwr_owed
    let flight ← congestion.flight self1.incarnation.send.una self1.incarnation.send.max
    let (c2, c3) ←
      match self1.settings.algorithm with
      | congestion.Algorithm.Reno => do
        let c4 ←
          congestion.timeout self1.incarnation.congestion flight
            self1.incarnation.send.max
            (self1.incarnation.send.una < self1.incarnation.send_cold.timer_resent_end)
        ok (c4, self1.incarnation.cc)
      | congestion.Algorithm.Cubic => do
        let (c4, cb) ←
          congestion.cubic_timeout self1.incarnation.congestion
            self1.incarnation.cc.cubic flight self1.incarnation.send.max
            (self1.incarnation.send.una < self1.incarnation.send_cold.timer_resent_end)
        ok (c4, ({ cubic := cb } : conn.Cc))
    let c4 ←
      if (¬ (self1.incarnation.send.una = self1.incarnation.send.iss)) &&
          (self1.incarnation.send.window = 0#u64)
      then ok { c2 with recovery := congestion.Recovery.None }
      else ok c2
    ok ({ self1.incarnation.agreed with ecn := e }, c4, b7, c3, self1.settings)

private def retransmitTail (self1 : conn.Conn B E) (sackedCleared : assemble.Runs E)
    (prevLossStart prevLossEnd now : U64) : Result (conn.Conn B E) := do
  let b4 ←
    conn.Incarnation.flight_beyond_probe
      (retransPreProbeIncarnation self1 prevLossStart prevLossEnd)
  let (a, c, b5, c1, s2) ← congStep self1 b4
  let self2 ←
    conn.Conn.refresh_cold_mask iR iM eR eM
      { self1 with
        incarnation := { self1.incarnation with
          cold_mask := retransColdMask self1, agreed := a, congestion := c,
          retrans := { self1.incarnation.retrans with
            retransmissions := retransCount self1, r1_advised := retransR1Advised self1,
            negative_advice_owed := retransNegativeAdvice self1 },
          karn := { self1.incarnation.karn with active := false },
          ecn := { self1.incarnation.ecn with
            cwr_owed := b5, reduced_until := self1.incarnation.send.max, timer_hold := false },
          send_cold := { self1.incarnation.send_cold with
            prev_loss_start := prevLossStart, prev_loss_end := prevLossEnd,
            sack_resent := 0#u64, ep_seg_budget := 0#u64, ep_seg_sent := 0#u64 },
          cc := c1 },
        settings := s2, reports := retransReports self1, sacked := sackedCleared }
  let t ←
    fictionet_core.rtt.Tcp.expire self2.incarnation.rtt_config
      self2.incarnation.rtt (self1.incarnation.send.una = self1.incarnation.send.iss)
  let i4 ←
    if self1.incarnation.send.una = self1.incarnation.send.iss
    then ok self2.incarnation.send.iss else ok self2.incarnation.send.una
  let i5 ← conn.Conn.unsent iR iM eR eM (retransPreUnsent self2 i4 t)
  let r4 ←
    if ((¬ (self1.incarnation.send.una = self1.incarnation.send.iss)) &&
        (self1.incarnation.send.window = 0#u64)) && (i5 > 0#u64)
    then ok conn.Resend.First else ok conn.Resend.No
  let i6 ← conn.Conn.rto_ms iR iM eR eM (retransPreRto self2 r4 i4 t)
  let i7 ← lift (core.num.U64.saturating_add now i6)
  ok { self2 with incarnation := { self2.incarnation with
    resend := r4, timers := { self2.incarnation.timers with retransmit := i7, persist := seq.FAR },
    send := { self2.incarnation.send with next := i4 }, rtt := t } }

private def retransmitBody (self1 : conn.Conn B E) (elapsed now : U64) : Result (conn.Conn B E) :=
  if retransR2Expired self1 elapsed then do
    let b4 ← conn.ReopenState.has_saved self1.reopen
    if (retransIsSynReceived self1 && self1.reopen.from_tw) && b4 then
      arrive.Conn.restore_time_wait_at iR iM eR eM (retransAged self1) now
    else
      if retransIsSynReceived self1 &&
          (match self1.incarnation.opened with | .Active => false | .Passive => true) then
        arrive.Conn.listen_again iR iM eR eM (retransAged self1)
      else do
        let r1 ← ring.Ring.clear iR iM self1.send_buffer
        let r3 ← ring.Ring.clear iR iM self1.recv_buffer
        let r4 ← assemble.Runs.clear eR eM self1.early
        let r5 ← assemble.Runs.clear eR eM self1.sacked
        arrive.Conn.close_row iR iM eR eM
          { retransAged self1 with
            reports := { retransReports self1 with close := .Aborted, pending := true },
            sacked := r5,
            send_buffer := r1,
            recv_buffer := r3,
            early := r4 }
  else if self1.incarnation.send.max = self1.incarnation.send.una then
    output.Conn.backoff_waiting_first iR iM eR eM (retransAged self1) now
      (decide (self1.incarnation.send.una = self1.incarnation.send.iss))
  else do
    let sackedCleared ← assemble.Runs.clear eR eM self1.sacked
    let (pls, ple) ← spanStep self1
    retransmitTail iR iM eR eM self1 sackedCleared pls ple now

private theorem count_step_eq (self1 : conn.Conn B E) :
    (if (retransSince self1 < seq.FAR) &&
        (¬ (((¬ (self1.incarnation.send.una = self1.incarnation.send.iss)) &&
          (self1.incarnation.send.window = 0#u64)) && retransProbeAnswered self1))
      then ok (core.num.U8.saturating_add self1.incarnation.retrans.retransmissions 1#u8)
      else ok self1.incarnation.retrans.retransmissions) = ok (retransCount self1) := by
  unfold retransCount retransCounts retransZeroWindow
  split <;> rfl

private theorem retransmit_timeout_body_eq (self : conn.Conn B E) (now : U64) :
    output.Conn.retransmit_timeout iR iM eR eM self now = (do
      let self1 ← conn.Conn.clear_limited_transmit iR iM eR eM self
      let elapsed ← seq.sub0 now (retransSince self1)
      retransmitBody iR iM eR eM self1 elapsed now) := by
  unfold output.Conn.retransmit_timeout
  refine congrArg (fun next => Aeneas.Std.bind _ next) (funext fun self1 => ?_)
  rw [since_step_eq self1, bind_ok]
  refine congrArg (fun next => Aeneas.Std.bind _ next) (funext fun elapsed => ?_)
  rw [r2_step_eq self1, bind_ok]
  simp only [uncurry_apply_pair]
  refine (congrArg (fun r => Aeneas.Std.bind r _)
    (?_ : _ = ok (retransProbeAnswered self1))).trans ?_
  · unfold retransProbeAnswered; cases self1.incarnation.probe_answered <;> rfl
  rw [bind_ok, count_step_eq self1, bind_ok]
  refine (congrArg (fun r => Aeneas.Std.bind r _)
    (?_ : _ = ok (retransColdMask self1, retransR1Advised self1,
      retransNegativeAdvice self1, self1.settings, retransReports self1))).trans ?_
  · unfold retransColdMask retransR1Advised retransNegativeAdvice retransReports
      retransR1Reached retransZeroWindow
    cases h1 : ((retransSince self1 < seq.FAR) &&
        (retransCount self1 >= conn.R1_RETRANSMISSIONS)) &&
        (¬ (((¬ (self1.incarnation.send.una = self1.incarnation.send.iss)) &&
          (self1.incarnation.send.window = 0#u64)) && retransProbeAnswered self1))
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    · simp only [↓reduceIte, Bool.true_and]
      cases h2 : self1.incarnation.retrans.r1_advised
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, lift, bind_ok]
        cases h3 : self1.settings.reports
        · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
        · simp only [bind_ok, ↓reduceIte, uncurry_apply_pair]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true,
          bind_ok, uncurry_apply_pair]
  rw [bind_ok]
  simp only [uncurry_apply_pair]
  unfold retransmitBody
  refine congrArg₂ (ite _) ?_ ?_
  · refine (congrArg (fun r => Aeneas.Std.bind r _)
      (?_ : _ = ok (self1.incarnation.state, retransIsSynReceived self1))).trans ?_
    · unfold retransIsSynReceived; cases self1.incarnation.state <;> rfl
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    refine congrArg (fun next => Aeneas.Std.bind _ next) (funext fun b4 => ?_)
    refine congrArg₂ (ite _) ?_ ?_
    · rfl
    · refine (congrArg (fun r => Aeneas.Std.bind r _)
        (?_ : _ = ok (retransIsSynReceived self1))).trans ?_
      · unfold retransIsSynReceived; cases self1.incarnation.state <;> rfl
      rw [bind_ok]
      refine (congrArg (fun r => Aeneas.Std.bind r _)
        (?_ : _ = ok (self1.incarnation.opened, retransIsPassive self1))).trans ?_
      · unfold retransIsPassive; cases self1.incarnation.opened <;> rfl
      rw [bind_ok]
      simp only [uncurry_apply_pair]
      rfl
  · refine congrArg₂ (ite _) ?_ ?_
    · rfl
    · refine congrArg (fun next => Aeneas.Std.bind _ next) (funext fun sackedCleared => ?_)
      refine (congrArg (fun r => Aeneas.Std.bind r _)
        (?_ : _ = ok (self1.incarnation.congestion.recovery,
          retransIsFast self1.incarnation.congestion.recovery))).trans ?_
      · cases self1.incarnation.congestion.recovery <;> rfl
      rw [bind_ok]
      simp only [uncurry_apply_pair]
      rfl

private theorem span_step_to_run {self1 : conn.Conn B E} {res : U64 × U64}
    (h : spanStep self1 = ok res) : RetransLossSpan self1 res := by
  unfold spanStep retransIsFast at h
  cases hrec : self1.incarnation.congestion.recovery with
  | Fast =>
    rw [hrec] at h
    dsimp only at h
    simp only [↓reduceIte, lift, bind_ok] at h
    obtain ⟨span, hspan, hpair⟩ := Library.bind_ok_inv h
    simp only [Result.ok.injEq] at hpair
    subst hpair
    exact .fast hrec hspan
  | None | Timeout =>
    rw [hrec] at h
    dsimp only at h
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .other (by rw [hrec]; intro hc; cases hc)

private theorem span_step_of_run {self1 : conn.Conn B E} {pls ple : U64}
    (hrun : RetransLossSpan self1 (pls, ple)) :
    spanStep self1 = ok (pls, ple) := by
  unfold spanStep retransIsFast
  match hrun with
  | .fast (fast_rec := hrec) (span_ok := hspan) =>
    rw [hrec]
    dsimp only
    simp only [↓reduceIte, lift, hspan, bind_ok]
  | .other (not_fast := hrec) =>
    cases hrec_eq : self1.incarnation.congestion.recovery with
    | Fast => exact absurd hrec_eq hrec
    | None | Timeout =>
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]

private theorem cwr_off_eq {self1 : conn.Conn B E} (hecn : self1.incarnation.agreed.ecn = .Off) :
    self1.incarnation.ecn.cwr_owed = retransCwrOwed self1 := by
  unfold retransCwrOwed; rw [hecn]

private theorem cwr_on_eq {self1 : conn.Conn B E} (hecn : self1.incarnation.agreed.ecn = .On) :
    true = retransCwrOwed self1 := by
  unfold retransCwrOwed; rw [hecn]

private theorem tuple_cwr_on {α β γ δ : Type} {a : α} {b : β} {c : γ} {d : δ} {self1 : conn.Conn B E}
    (hecn : self1.incarnation.agreed.ecn = .On) :
    (a, b, true, c, d) = (a, b, retransCwrOwed self1, c, d) := by
  rw [cwr_on_eq hecn]

private theorem cong_step_to_run {self1 : conn.Conn B E} {beyondProbe : Bool}
    {res : conn.Agreed × congestion.Congestion × Bool × conn.Cc × conn.Settings}
    (h : congStep self1 beyondProbe = ok res) :
    ∃ cg cwrOwed cc,
      res = (self1.incarnation.agreed, cg, cwrOwed, cc, self1.settings) ∧
      RetransTimeoutCongestion self1 beyondProbe (cg, cwrOwed, cc) := by
  unfold congStep at h
  rw [probe_guard_eq self1 beyondProbe] at h
  cases hp : (retransZeroWindow self1 && !beyondProbe)
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
    cases hecn : self1.incarnation.agreed.ecn with
    | Off =>
      rw [hecn] at h
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨flight, hfl, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨c2, c3⟩, hmatch, h⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      rw [zero_win_recovery_step_eq self1 c2, bind_ok] at h
      have hres := Library.ok_inj h
      rw [agreed_with_ecn_eq self1.incarnation.agreed .Off hecn, cwr_off_eq hecn] at hres
      cases halg : self1.settings.algorithm
      · rw [halg] at hmatch
        obtain ⟨cg0, hto, hpair⟩ := Library.bind_ok_inv hmatch
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hpair)
        exact ⟨_, _, _, hres.symm, .reno hp halg hfl hto⟩
      · rw [halg] at hmatch
        obtain ⟨⟨cg0, cb⟩, hto, hpair⟩ := Library.bind_ok_inv hmatch
        simp only [uncurry_apply_pair] at hpair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hpair)
        exact ⟨_, _, _, hres.symm, .cubic hp halg hfl hto⟩
    | On =>
      rw [hecn] at h
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte] at h
      obtain ⟨flight, hfl, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨c2, c3⟩, hmatch, h⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      rw [zero_win_recovery_step_eq self1 c2, bind_ok] at h
      have hres := Library.ok_inj h
      rw [agreed_with_ecn_eq self1.incarnation.agreed .On hecn, tuple_cwr_on hecn] at hres
      cases halg : self1.settings.algorithm
      · rw [halg] at hmatch
        obtain ⟨cg0, hto, hpair⟩ := Library.bind_ok_inv hmatch
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hpair)
        exact ⟨_, _, _, hres.symm, .reno hp halg hfl hto⟩
      · rw [halg] at hmatch
        obtain ⟨⟨cg0, cb⟩, hto, hpair⟩ := Library.bind_ok_inv hmatch
        simp only [uncurry_apply_pair] at hpair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hpair)
        exact ⟨_, _, _, hres.symm, .cubic hp halg hfl hto⟩
  · simp only [hp, ↓reduceIte] at h
    obtain ⟨recover, hrec, hret⟩ := Library.bind_ok_inv h
    have hres := Library.ok_inj hret
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨hzw, hnb⟩ := hp
    exact ⟨_, _, _, hres.symm, .zero_window_probe hzw hnb hrec⟩

private theorem cong_step_of_run {self1 : conn.Conn B E} {beyondProbe : Bool}
    {cg : congestion.Congestion} {cwrOwed : Bool} {cc : conn.Cc}
    (hrun : RetransTimeoutCongestion self1 beyondProbe (cg, cwrOwed, cc)) :
    congStep self1 beyondProbe =
      ok (self1.incarnation.agreed, cg, cwrOwed, cc, self1.settings) := by
  unfold congStep
  rw [probe_guard_eq self1 beyondProbe]
  match hrun with
  | .zero_window_probe (zero_win := hzw) (not_beyond := hnb) (recover_ok := hrec) =>
    simp only [hzw, hnb, Bool.not_false, Bool.and_self, ↓reduceIte, hrec, bind_ok]
  | .reno (not_probe := hnp) (alg := halg) (flight_ok := hfl) (timeout_ok := hto) =>
    simp only [hnp, Bool.false_eq_true, ↓reduceIte]
    refine (congrArg (fun r => Aeneas.Std.bind r _)
      (?_ : _ = ok (self1.incarnation.agreed.ecn,
        match self1.incarnation.agreed.ecn with | .Off => false | .On => true))).trans ?_
    · cases self1.incarnation.agreed.ecn <;> rfl
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    rw [cwr_if_eq self1, bind_ok, hfl, bind_ok]
    simp only [halg, hto, bind_ok, uncurry_apply_pair]
    rw [zero_win_recovery_step_eq self1 _, bind_ok]
  | .cubic (not_probe := hnp) (alg := halg) (flight_ok := hfl) (timeout_ok := hto) =>
    simp only [hnp, Bool.false_eq_true, ↓reduceIte]
    refine (congrArg (fun r => Aeneas.Std.bind r _)
      (?_ : _ = ok (self1.incarnation.agreed.ecn,
        match self1.incarnation.agreed.ecn with | .Off => false | .On => true))).trans ?_
    · cases self1.incarnation.agreed.ecn <;> rfl
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    rw [cwr_if_eq self1, bind_ok, hfl, bind_ok]
    simp only [halg, hto, bind_ok, uncurry_apply_pair]
    rw [zero_win_recovery_step_eq self1 _, bind_ok]

private inductive RetransTailResult {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self1 : conn.Conn B E) (sackedCleared : assemble.Runs E)
    (prevLossStart prevLossEnd now : U64) (out : conn.Conn B E) : Prop where
  | mk {beyondProbe : Bool} {cg : congestion.Congestion} {cwrOwed : Bool} {cc : conn.Cc}
      {self2 : conn.Conn B E} {t : fictionet_core.rtt.Tcp} {unsent rto : U64}
      (out_eq : out = retransArmed self2 now (retransResend self1 unsent) (retransNextSeq self1 self2) t rto)
      (beyond_ok : conn.Incarnation.flight_beyond_probe
        (retransPreProbeIncarnation self1 prevLossStart prevLossEnd) = ok beyondProbe)
      (cong_run : RetransTimeoutCongestion self1 beyondProbe (cg, cwrOwed, cc))
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (retransPreRefresh self1 sackedCleared prevLossStart prevLossEnd cg cwrOwed cc) = ok self2)
      (expire_ok : fictionet_core.rtt.Tcp.expire self2.incarnation.rtt_config self2.incarnation.rtt
        (decide (self1.incarnation.send.una = self1.incarnation.send.iss)) = ok t)
      (unsent_ok : conn.Conn.unsent iR iM eR eM
        (retransPreUnsent self2 (retransNextSeq self1 self2) t) = ok unsent)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM
        (retransPreRto self2 (retransResend self1 unsent) (retransNextSeq self1 self2) t) = ok rto) :
      RetransTailResult iR iM eR eM self1 sackedCleared prevLossStart prevLossEnd now out

private theorem retransmitTail_to_run {self1 : conn.Conn B E}
    {sackedCleared : assemble.Runs E} {prevLossStart prevLossEnd now : U64} {out : conn.Conn B E}
    (h : retransmitTail iR iM eR eM self1 sackedCleared prevLossStart prevLossEnd now = ok out) :
    RetransTailResult iR iM eR eM self1 sackedCleared prevLossStart prevLossEnd now out := by
  unfold retransmitTail at h
  obtain ⟨beyondProbe, hbeyond, h⟩ := Library.bind_ok_inv h
  obtain ⟨tup, hcong_raw, h⟩ := Library.bind_ok_inv h
  obtain ⟨cg, cwrOwed, cc, hpair, hcong⟩ := cong_step_to_run hcong_raw
  subst hpair
  simp only [uncurry_apply_pair] at h
  obtain ⟨self2, hrefresh, h⟩ := Library.bind_ok_inv h
  obtain ⟨t, hexpire, h⟩ := Library.bind_ok_inv h
  rw [next_seq_step_eq self1 self2, bind_ok] at h
  obtain ⟨unsent, hunsent, h⟩ := Library.bind_ok_inv h
  rw [resend_step_eq self1 unsent, bind_ok] at h
  obtain ⟨rto, hrto, h⟩ := Library.bind_ok_inv h
  simp only [lift, bind_ok, Result.ok.injEq] at h
  subst h
  exact .mk rfl hbeyond hcong hrefresh hexpire hunsent hrto

private theorem retransmitTail_of_run {self1 self2 : conn.Conn B E}
    {sackedCleared : assemble.Runs E} {prevLossStart prevLossEnd now unsent rto : U64}
    {beyondProbe cwrOwed : Bool} {cg : congestion.Congestion} {cc : conn.Cc}
    {t : fictionet_core.rtt.Tcp}
    (hbeyond : conn.Incarnation.flight_beyond_probe
      (retransPreProbeIncarnation self1 prevLossStart prevLossEnd) = ok beyondProbe)
    (hcong : RetransTimeoutCongestion self1 beyondProbe (cg, cwrOwed, cc))
    (hrefresh : conn.Conn.refresh_cold_mask iR iM eR eM
      (retransPreRefresh self1 sackedCleared prevLossStart prevLossEnd cg cwrOwed cc) = ok self2)
    (hexpire : fictionet_core.rtt.Tcp.expire self2.incarnation.rtt_config self2.incarnation.rtt
      (decide (self1.incarnation.send.una = self1.incarnation.send.iss)) = ok t)
    (hunsent : conn.Conn.unsent iR iM eR eM
      (retransPreUnsent self2 (retransNextSeq self1 self2) t) = ok unsent)
    (hrto : conn.Conn.rto_ms iR iM eR eM
      (retransPreRto self2 (retransResend self1 unsent) (retransNextSeq self1 self2) t) = ok rto) :
    retransmitTail iR iM eR eM self1 sackedCleared prevLossStart prevLossEnd now =
      ok (retransArmed self2 now (retransResend self1 unsent) (retransNextSeq self1 self2) t
        rto) := by
  unfold retransmitTail
  rw [hbeyond, bind_ok, cong_step_of_run hcong, bind_ok]
  simp only [uncurry_apply_pair]
  rw [hrefresh, bind_ok, hexpire, bind_ok, next_seq_step_eq self1 self2, bind_ok,
    hunsent, bind_ok, resend_step_eq self1 unsent, bind_ok, hrto, bind_ok]
  simp only [lift, bind_ok]

theorem retransmit_timeout_to_run {self : conn.Conn B E} {now : U64} {out : conn.Conn B E}
    (h : output.Conn.retransmit_timeout iR iM eR eM self now = ok out) :
    RetransmitTimeoutRun iR iM eR eM self now out := by
  rw [retransmit_timeout_body_eq] at h
  obtain ⟨self1, hclear, h⟩ := Library.bind_ok_inv h
  obtain ⟨elapsed, helapsed, h⟩ := Library.bind_ok_inv h
  unfold retransmitBody at h
  cases hr2 : retransR2Expired self1 elapsed with
  | true =>
    simp only [hr2, ↓reduceIte] at h
    obtain ⟨hasSaved, hsaved, h⟩ := Library.bind_ok_inv h
    cases hrest : (retransIsSynReceived self1 && self1.reopen.from_tw) &&
        hasSaved with
    | true =>
      simp only [hrest, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at hrest
      obtain ⟨⟨hsyn_b, htw⟩, hsb⟩ := hrest
      have hsyn := is_syn_received_eq_true.mp hsyn_b
      subst hsb
      exact .restore_time_wait hclear helapsed hr2 hsyn htw hsaved h
    | false =>
      simp only [hrest, Bool.false_eq_true, ↓reduceIte] at h
      cases hlist : retransIsSynReceived self1 &&
          (match self1.incarnation.opened with | .Active => false | .Passive => true) with
      | true =>
        simp only [hlist, ↓reduceIte] at h
        simp only [Bool.and_eq_true] at hlist
        obtain ⟨hsyn_b, hop⟩ := hlist
        have hsyn := is_syn_received_eq_true.mp hsyn_b
        have hnr : (self1.reopen.from_tw && hasSaved) = false := by
          simp only [hsyn_b, Bool.true_and] at hrest
          exact hrest
        cases hop_eq : self1.incarnation.opened with
        | Active => rw [hop_eq] at hop; cases hop
        | Passive => exact .listen_again hclear helapsed hr2 hsaved hnr hsyn hop_eq h
      | false =>
        simp only [hlist, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨sendCleared, hcs, h⟩ := Library.bind_ok_inv h
        obtain ⟨recvCleared, hcr, h⟩ := Library.bind_ok_inv h
        obtain ⟨earlyCleared, hce, h⟩ := Library.bind_ok_inv h
        obtain ⟨sackedCleared, hck, h⟩ := Library.bind_ok_inv h
        exact .abort_close hclear helapsed hr2 hsaved hrest hlist hcs hcr hce hck h
  | false =>
    simp only [hr2, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hflight : self1.incarnation.send.max = self1.incarnation.send.una
    · rw [ite_eq_left hflight] at h
      exact .backoff_waiting_first hclear helapsed hr2 hflight h
    · rw [ite_eq_right hflight] at h
      obtain ⟨sackedCleared, hck, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨pls, ple⟩, hsp_raw, h⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have hspan := span_step_to_run hsp_raw
      cases retransmitTail_to_run iR iM eR eM h with
      | mk hout hbeyond hcong hrefresh hexpire hunsent hrto =>
        rw [hout]
        exact .retransmit hclear helapsed hr2 hflight hck hspan hbeyond hcong
          hrefresh hexpire hunsent hrto

theorem retransmit_timeout_of_run {self : conn.Conn B E} {now : U64} {out : conn.Conn B E}
    (run : RetransmitTimeoutRun iR iM eR eM self now out) :
    output.Conn.retransmit_timeout iR iM eR eM self now = ok out := by
  rw [retransmit_timeout_body_eq]
  match run with
  | .restore_time_wait (self1 := self1) (clear_ok := hclear) (elapsed_ok := helapsed)
      (r2_expired := hr2) (syn_recv := hsyn) (from_tw := htw) (has_saved := hsaved)
      (restore_ok := hrestore) =>
    rw [hclear, bind_ok, helapsed, bind_ok]
    unfold retransmitBody
    simp only [hr2, ↓reduceIte]
    rw [hsaved, bind_ok]
    have hcond : ((retransIsSynReceived self1 && self1.reopen.from_tw) && true) = true := by
      simp only [is_syn_received_eq_true.mpr hsyn, htw, Bool.and_self]
    rw [hcond]
    simp only [↓reduceIte]
    exact hrestore
  | .listen_again (self1 := self1) (hasSaved := hasSaved) (clear_ok := hclear)
      (elapsed_ok := helapsed) (r2_expired := hr2) (has_saved := hsaved) (not_restore := hnr)
      (syn_recv := hsyn) (passive := hop) (listen_ok := hlisten) =>
    rw [hclear, bind_ok, helapsed, bind_ok]
    unfold retransmitBody
    simp only [hr2, ↓reduceIte]
    rw [hsaved, bind_ok]
    have hcond1 : ((retransIsSynReceived self1 && self1.reopen.from_tw) && hasSaved) = false := by
      simp only [is_syn_received_eq_true.mpr hsyn, Bool.true_and, hnr]
    have hcond2 : (retransIsSynReceived self1 &&
        (match self1.incarnation.opened with | .Active => false | .Passive => true)) = true := by
      simp only [is_syn_received_eq_true.mpr hsyn, hop, Bool.and_self]
    rw [hcond1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcond2]
    simp only [↓reduceIte]
    exact hlisten
  | .abort_close (clear_ok := hclear) (elapsed_ok := helapsed) (r2_expired := hr2)
      (has_saved := hsaved) (not_restore := hnr) (not_listen := hnl) (clear_send := hcs)
      (clear_recv := hcr) (clear_early := hce) (clear_sacked := hck) (close_ok := hclose) =>
    rw [hclear, bind_ok, helapsed, bind_ok]
    unfold retransmitBody
    simp only [hr2, ↓reduceIte]
    rw [hsaved, bind_ok]
    simp only [hnr, Bool.false_eq_true, ↓reduceIte, hnl]
    rw [hcs, bind_ok, hcr, bind_ok, hce, bind_ok, hck, bind_ok]
    exact hclose
  | .backoff_waiting_first (clear_ok := hclear) (elapsed_ok := helapsed) (r2_active := hr2)
      (no_flight := hflight) (backoff_ok := hbackoff) =>
    rw [hclear, bind_ok, helapsed, bind_ok]
    unfold retransmitBody
    simp only [hr2, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left hflight]
    exact hbackoff
  | .retransmit (clear_ok := hclear) (elapsed_ok := helapsed) (r2_active := hr2)
      (has_flight := hflight) (clear_sacked := hck) (span_run := hspan) (beyond_ok := hbeyond)
      (cong_run := hcong) (refresh_ok := hrefresh) (expire_ok := hexpire)
      (unsent_ok := hunsent) (rto_ok := hrto) =>
    rw [hclear, bind_ok, helapsed, bind_ok]
    unfold retransmitBody
    simp only [hr2, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right hflight, hck, bind_ok, span_step_of_run hspan, bind_ok]
    simp only [uncurry_apply_pair]
    exact retransmitTail_of_run iR iM eR eM hbeyond hcong hrefresh hexpire hunsent hrto

/-- The effect lemma of `retransmit_timeout`, the only proof that unfolds it. -/
theorem retransmit_timeout_effect (self : conn.Conn B E) (now : U64) (out : conn.Conn B E) :
    output.Conn.retransmit_timeout iR iM eR eM self now = ok out ↔
      RetransmitTimeoutRun iR iM eR eM self now out :=
  ⟨retransmit_timeout_to_run iR iM eR eM, retransmit_timeout_of_run iR iM eR eM⟩

/-- `RetransmitTimeoutRun` is deterministic. -/
theorem RetransmitTimeoutRun.det {self : conn.Conn B E} {now : U64} {r1 r2 : conn.Conn B E}
    (h1 : RetransmitTimeoutRun iR iM eR eM self now r1)
    (h2 : RetransmitTimeoutRun iR iM eR eM self now r2) : r1 = r2 := by
  have e1 := retransmit_timeout_of_run iR iM eR eM h1
  have e2 := retransmit_timeout_of_run iR iM eR eM h2
  rw [e1, Result.ok.injEq] at e2
  exact e2

end TcpEffect
