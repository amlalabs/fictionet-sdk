import FictionetLayerTcp
import TcpLayer.Effect.Ring.Clear
import Library
import TcpLayer.Effect.Conn.ReopenNone
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynSent.Specs
import TcpLayer.Lemmas.Handshake.Tick.Specs.PostRestoreTwTimers
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.BackoffIdle
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Congestion.Flight
import TcpLayer.Effect.Output.BackoffWaitingFirst
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutOk

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeSynSentSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTickSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv)

def repOn : conn.ReportSwitch → Bool
  | .On => true
  | .Off => false

private def ecnOn : conn.Ecn → Bool
  | .On => true
  | .Off => false

/-- The first R1 is reported to the application. -/
def synR1On {B E : Type} (c : conn.Conn B E) : Bool :=
  synR1New c && repOn c.settings.reports

def synR1Reports {B E : Type} (c : conn.Conn B E) : conn.Reports :=
  { c.reports with
    r1 := if synR1On c then true else c.reports.r1,
    pending := if synR1On c then true else c.reports.pending }

/-- The row after the R1 bookkeeping of `retransmit_timeout`, which first cancels
an active path retry (`retransmitCancelled`). -/
def synR1Row {B E : Type} (c : conn.Conn B E) : conn.Conn B E :=
  { TcpLayerTopTimersTickRto.clearLimitedTransmit c with
    incarnation.cold_mask := if synR1New c then (TcpLayerTopTimersTickRto.clearLimitedTransmit c).incarnation.cold_mask ||| conn.COLD_RX
      else (TcpLayerTopTimersTickRto.clearLimitedTransmit c).incarnation.cold_mask,
    incarnation.retrans := { c.incarnation.retrans with
      retransmissions := synCount c,
      r1_advised := if synR1Fire c then true else c.incarnation.retrans.r1_advised,
      negative_advice_owed := if synR1Fire c then true else c.incarnation.retrans.negative_advice_owed },
    reports := synR1Reports c,
    flight := TcpEffect.flightCancelled c.flight }

/-- The R1 row keeps the `COLD_DEFERRED` bit. -/
theorem synR1Row_deferred {B E : Type} (c : conn.Conn B E) :
    ((synR1Row c).incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨m, ls, lc, hL, hd, -, -⟩ := limitedCleared_facts c
  unfold synR1Row
  rw [hL]
  dsimp only
  split
  · rw [or_rx_keep _ _ (by simp only [conn.COLD_RX_eq, conn.COLD_DEFERRED_eq]; decide)]; exact hd
  · exact hd

/-- A backoff leaves the deferral mark as it was, or takes it off. -/
theorem backoffColdMask_deferred {B E : Type} (row : conn.Conn B E) :
    (TcpEffect.backoffColdMask row &&& conn.COLD_DEFERRED) =
        (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) ∨
      (TcpEffect.backoffColdMask row &&& conn.COLD_DEFERRED) = 0#u8 := by
  unfold TcpEffect.backoffColdMask
  split
  · exact .inr (UScalar.eq_of_val_eq ((UScalar.val_and _ _).trans (TcpEffect.cold_clear _)))
  · exact .inl rfl

/-- The R1 row, with any estimator and timers, keeps `ColdMaskSound`. -/
theorem synR1Row_sound {B E : Type} (c : conn.Conn B E)
    (rtt1 : fictionet_core.rtt.Tcp) (t : conn.Timers) (hcms : ColdMaskSound c) :
    ColdMaskSound { synR1Row c with incarnation.rtt := rtt1, incarnation.timers := t } := by
  obtain ⟨m, ls, lc, hL, -, htx, hrx⟩ := limitedCleared_facts c
  have hnew : synR1New c = (synR1Fire c && !c.incarnation.retrans.r1_advised) := rfl
  unfold synR1Row
  rw [hL]
  constructor
  · intro h
    have hc : coldTx c = true := h
    have hm := hcms.1 hc
    dsimp only
    split
    · rw [or_rx_keep _ _ (by simp only [conn.COLD_RX_eq, conn.COLD_TX_eq]; decide), htx]; exact hm
    · rw [htx]; exact hm
  · intro h
    dsimp only
    split
    · exact or_rx_set _
    · rename_i hn
      rw [hrx]
      apply hcms.2
      have hr1 : (if synR1Fire c = true then true else c.incarnation.retrans.r1_advised) = true →
          c.incarnation.retrans.r1_advised = true := by
        intro h1
        by_cases hf : synR1Fire c = true
        · cases ha : c.incarnation.retrans.r1_advised
          · exfalso; apply hn; rw [hnew, hf, ha]; rfl
          · rfl
        · simpa [hf] using h1
      unfold coldRx at h ⊢
      simp only [Bool.or_eq_true] at h ⊢
      rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hr1 h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h


/-! ## What `retransmit_timeout` reads on a SYN row

On a row whose SYN is not acknowledged (SND.UNA = ISS) there is no
zero-window probe, the retries started at `retry_since`, the count is
`synCount`, R1 is `synR1Fire`, R2 is `SynR2Due`, and the row every outcome
goes on with is `synR1Row`. -/

/-- No zero-window probe on a SYN row. -/
theorem zeroWindow_syn {B E : Type} (c : conn.Conn B E)
    (huna : c.incarnation.send.una = c.incarnation.send.iss) :
    TcpLayerRetransmitTimeout.zeroWindow (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) = false := by
  unfold TcpLayerRetransmitTimeout.zeroWindow
  simp [huna]

/-- The retries of a SYN row started at `retry_since`. -/
theorem since_syn {B E : Type} (c : conn.Conn B E)
    (huna : c.incarnation.send.una = c.incarnation.send.iss) :
    TcpLayerRetransmitTimeout.since (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) =
      c.incarnation.retrans.retry_since := by
  unfold TcpLayerRetransmitTimeout.since
  rw [zeroWindow_syn c huna]
  rfl

/-- A SYN row has no answered zero-window probe. -/
theorem probeAnswered_syn {B E : Type} (c : conn.Conn B E)
    (huna : c.incarnation.send.una = c.incarnation.send.iss) :
    TcpLayerRetransmitTimeout.probeAnswered (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) = false := by
  unfold TcpLayerRetransmitTimeout.probeAnswered
  rw [zeroWindow_syn c huna]
  rfl

/-- The count of a SYN row's timeout is `synCount`. -/
theorem counted_syn {B E : Type} (c : conn.Conn B E)
    (huna : c.incarnation.send.una = c.incarnation.send.iss) :
    TcpLayerRetransmitTimeout.counted (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) = synCount c := by
  unfold TcpLayerRetransmitTimeout.counted synCount
  rw [since_syn c huna, probeAnswered_syn c huna]
  by_cases h : c.incarnation.retrans.retry_since < seq.FAR <;> simp [h]

/-- R1 is reached at a SYN row's timeout exactly when `synR1Fire`. -/
theorem r1Reached_syn {B E : Type} (c : conn.Conn B E)
    (huna : c.incarnation.send.una = c.incarnation.send.iss) :
    TcpLayerRetransmitTimeout.r1Reached (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) = synR1Fire c := by
  unfold TcpLayerRetransmitTimeout.r1Reached synR1Fire
  rw [since_syn c huna, counted_syn c huna, probeAnswered_syn c huna]
  simp

/-- The R2 time of a SYN row is the SYN's. -/
theorem r2Limit_syn {B E : Type} (c : conn.Conn B E)
    (huna : c.incarnation.send.una = c.incarnation.send.iss) :
    TcpLayerRetransmitTimeout.r2Limit (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) =
      c.incarnation.retrans.r2_syn_ms := by
  unfold TcpLayerRetransmitTimeout.r2Limit
  exact ite_eq_left huna

/-- R2 is reached at a SYN row's timeout, `el` after `retry_since`, exactly
when `SynR2Due`. -/
theorem r2Due_syn {B E : Type} (c : conn.Conn B E)
    (huna : c.incarnation.send.una = c.incarnation.send.iss) (now el : U64)
    (elapsed : el.val = now.val - c.incarnation.retrans.retry_since.val) :
    TcpLayerRetransmitTimeout.r2Due (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) el = true ↔
      SynR2Due c now := by
  unfold TcpLayerRetransmitTimeout.r2Due SynR2Due
  rw [since_syn c huna, counted_syn c huna, r2Limit_syn c huna, probeAnswered_syn c huna]
  simp [UScalar.lt_equiv, UScalar.le_equiv, elapsed, and_assoc]

/-- On a SYN row the row every outcome of `retransmit_timeout` goes on with is
`synR1Row`. -/
theorem advised_syn {B E : Type}
    (c : conn.Conn B E) (huna : c.incarnation.send.una = c.incarnation.send.iss) :
    TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) = synR1Row c := by
  have hr1 := r1Reached_syn c huna
  have hmask : TcpLayerRetransmitTimeout.coldMask (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) =
      if synR1New c then
        (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)).incarnation.cold_mask ||| conn.COLD_RX
      else (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)).incarnation.cold_mask := by
    unfold TcpLayerRetransmitTimeout.coldMask TcpLayerRetransmitTimeout.firstR1
    rw [hr1]
    rfl
  have hadvised : TcpLayerRetransmitTimeout.r1Advised (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) =
      if synR1Fire c then true else c.incarnation.retrans.r1_advised := by
    unfold TcpLayerRetransmitTimeout.r1Advised
    rw [hr1]
    cases synR1Fire c <;> rfl
  have howed : TcpLayerRetransmitTimeout.adviceOwed (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) =
      if synR1Fire c then true else c.incarnation.retrans.negative_advice_owed := by
    unfold TcpLayerRetransmitTimeout.adviceOwed
    rw [hr1]
    cases synR1Fire c <;> rfl
  have hreports : TcpLayerRetransmitTimeout.r1Reports (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) =
      synR1Reports c := by
    unfold TcpLayerRetransmitTimeout.r1Reports TcpLayerRetransmitTimeout.firstR1
      TcpLayerRetransmitTimeout.reportsOn synR1Reports synR1On synR1New repOn
    rw [hr1]
    dsimp only [TcpLayerTopTimersTickRto.clearLimitedTransmit]
    cases synR1Fire c <;> cases c.incarnation.retrans.r1_advised <;> cases c.settings.reports <;> rfl
  unfold TcpLayerRetransmitTimeout.advised synR1Row
  rw [hmask, counted_syn c huna, hadvised, howed, hreports]

/-! ## `output.Conn.retransmit_timeout` on `SynSent` / `SynReceived` -/

/-- `retransmit_timeout` on a SYN row, read through `retransmit_timeout_effect`.
At R2 a SYN-RECEIVED row opened passively whose user has not called CLOSE goes back
to LISTEN, and any other row closes `Aborted`. Before R2 the timer backs off,
or the SYN is sent again. -/
theorem retransmit_timeout_syn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64)
    (hsyn : c.state = .SynSent ∨ c.state = .SynReceived)
    (huna_eq : c.send.una = c.send.iss)
    (hrst : c.reset = .None)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded)
    (hcg : CongestionWf c.congestion c.cc.cubic) :
    ∃ c' : conn.Conn B E,
      output.Conn.retransmit_timeout bR bM eR eM c now = ok c' ∧
      (SynR2Due c now →
        (c.state = .SynReceived → c.opened = .Passive ∧ c.send.fin = .None →
          arrive.Conn.passive_back_to_listen bR bM eR eM (synR1Row c) = ok c') ∧
        (c.state = .SynSent ∨ ¬ (c.opened = .Passive ∧ c.send.fin = .None) →
          ∃ rs : conn.ReopenState,
            rs.from_tw = false ∧ rs.prev_max = seq.CYCLE ∧
            c' = { TcpLayerTopCloseSpec.closedRow { synR1Row c with
              send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
              early := { c.early with len := 0#usize, dropped := 0#u64 },
              sacked := { c.sacked with len := 0#usize, dropped := 0#u64 },
              incarnation.ended := some .ConnectionTimedOut,
              reports := { synR1Reports c with close := conn.CloseReport.Aborted, pending := true } } with
            owes := false, reopen := rs })) ∧
      (¬ SynR2Due c now → c.send.max = c.send.una →
        ∃ (rtt1 : fictionet_core.rtt.Tcp) (rto : U64),
          RttProofs.tcp rtt1 =
            RttSpec.FiniteTcp.expire ⟨RttProofs.config c.rtt_config, hvalid⟩ (RttProofs.tcp c.rtt) true ∧
          (RttProofs.tcp rtt1).Bounded ∧
          rto.val = min (RttProofs.tcp rtt1).rto seq.FAR.val ∧
          ∃ idleAt wakeAt keepAliveAt userTimeoutAt : U64,
            (c.timers.idle.val = min c.keep_alive_at.val c.user_timeout_at.val →
              idleAt.val = min keepAliveAt.val userTimeoutAt.val) ∧
            c' = { synR1Row c with
              incarnation.rtt := rtt1,
              incarnation.congestion.recover := c.send.iss,
              incarnation.send_cold.sack_dups := 0#u8,
              incarnation.ecn.reduced_until :=
                TcpLayerTier1.waitingFirstReducedUntil c.send true,
              incarnation.keep_alive_owed := conn.KeepAlive.No,
              incarnation.cold_mask := TcpEffect.backoffColdMask (synR1Row c),
              incarnation.timers := { c.timers with
                retransmit := core.num.U64.saturating_add now rto, idle := idleAt, wake := wakeAt },
              incarnation.keep_alive_at := keepAliveAt,
              incarnation.user_timeout_at := userTimeoutAt }) ∧
      (¬ SynR2Due c now → c.send.max ≠ c.send.una →
        c'.state = c.state ∧
        c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧ c'.changed = c.changed ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.resend = conn.Resend.No ∧
        c'.keep_alive_owed = c.keep_alive_owed ∧ c'.ts_recent = c.ts_recent ∧
        ((c'.cold_mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) ∨
          (c'.cold_mask &&& conn.COLD_DEFERRED) = 0#u8) ∧
        ColdMaskSound c' ∧
        c'.has_rx_ack_window = c.has_rx_ack_window ∧ c'.last_rx_ack_window = c.last_rx_ack_window ∧
        c'.now = c.now ∧ c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.ends = c.ends ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.agreed = c.agreed ∧
        c'.timers.persist = seq.FAR ∧ c'.timers.time_wait = c.timers.time_wait ∧
        c'.timers.ack = c.timers.ack ∧
        (TcpEffect.halfOpenPassive c = true ∧ c.idle = .On →
          c'.keep_alive_at = seq.FAR ∧
          c'.user_timeout_at.val = userTimeoutDeadline c' ∧
          c'.timers.idle = c'.user_timeout_at) ∧
        (¬ (TcpEffect.halfOpenPassive c = true ∧ c.idle = .On) →
          c'.timers.idle = c.timers.idle ∧
          c'.keep_alive_at = c.keep_alive_at ∧
          c'.user_timeout_at = c.user_timeout_at) ∧
        c'.timers.retransmit.val = min (now.val + min (RttProofs.tcp c'.rtt).rto seq.FAR.val) U64.max ∧
        c'.send = { c.send with next := c.send.iss } ∧
        c'.recv = c.recv ∧
        c'.send_buffer = c.send_buffer ∧ c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧
        c'.tw_at_far = c.tw_at_far ∧
        (seq.CYCLE.val < c.send.max.val → c.send.max.val < seq.LIMIT.val →
          CongestionWf c'.congestion c'.cc.cubic) ∧
        c'.congestion.mss = c.congestion.mss ∧
        c'.congestion.cwnd = c.congestion.mss ∧
        c'.congestion.recovery = congestion.Recovery.Timeout ∧
        (RttProofs.tcp c'.rtt).Bounded ∧
        RttProofs.tcp c'.rtt = RttSpec.FiniteTcp.expire ⟨RttProofs.config c.rtt_config, hvalid⟩ (RttProofs.tcp c.rtt) true ∧
        c'.rtt_config = c.rtt_config ∧
        c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.probe_answered = c.probe_answered ∧
        c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.retrans.retry_since = c.retrans.retry_since ∧
        c'.generation = c.generation ∧
        c'.retrans.retransmissions = synCount c ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ c'.retrans.una_since = c.retrans.una_since ∧
        c'.retrans.probe_since = c.retrans.probe_since ∧
        c'.karn.active = false ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧
        c'.challenge = c.challenge ∧ c'.reopen = c.reopen ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.ecn.timer_hold = false ∧
        (c.agreed.ecn = .On → c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
        (c.agreed.ecn = .Off → c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.send.max) ∧
        c'.sacked = { c.sacked with len := 0#usize, dropped := 0#u64 } ∧
        c'.recv_cold = c.recv_cold ∧ c'.settings = c.settings ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.reports.close = c.reports.close ∧
        c'.reports.urgent = c.reports.urgent ∧ c'.reports.urgent_remaining = c.reports.urgent_remaining ∧
        c'.reports.icmp = c.reports.icmp ∧
        c'.retrans.r1_advised = (if synR1Fire c then true else c.retrans.r1_advised) ∧
        c'.retrans.negative_advice_owed = (if synR1Fire c then true else c.retrans.negative_advice_owed) ∧
        c'.reports.r1 = (if synR1On c then true else c.reports.r1) ∧
        c'.reports.pending = (if synR1On c then true else c.reports.pending)) := by
  have hsyn' : c.incarnation.state = .SynSent ∨ c.incarnation.state = .SynReceived := hsyn
  have huna' : c.incarnation.send.una = c.incarnation.send.iss := huna_eq
  have hrst' : c.reset = conn.Reset.None := hrst
  obtain ⟨m0, ls0, lc0, hL, -, -, -⟩ := limitedCleared_facts c
  let cm1 : U8 := if synR1New c then m0 ||| conn.COLD_RX else m0
  let b1 : Bool := if synR1Fire c then true else c.incarnation.retrans.r1_advised
  let b2 : Bool := if synR1Fire c then true else c.incarnation.retrans.negative_advice_owed
  let rep1 : conn.Reports := synR1Reports c
  let R1x : conn.Conn B E :=
    { c with
      incarnation.cold_mask := cm1,
      incarnation.send_cold := { c.incarnation.send_cold with limited_sent := ls0, limited_credit := lc0 },
      incarnation.retrans := { c.incarnation.retrans with
        retransmissions := synCount c, r1_advised := b1, negative_advice_owed := b2 },
      reports := rep1,
      flight := TcpEffect.flightCancelled c.flight }
  have hrow1 : synR1Row c = R1x := by
    unfold synR1Row; rw [hL]
  have hcm1_def : (cm1 &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, UScalar.val_and]
    have h := synR1Row_deferred c
    rw [hrow1] at h
    exact h
  have hadv : TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) = R1x :=
    (advised_syn c huna').trans hrow1
  have hcl := conn.Conn.clear_limited_transmit_eq bR bM eR eM (TcpLayerRetransmitTimeout.retransmitCancelled c)
  have hElapsed : ∀ {el : U64},
      seq.sub0 now (TcpLayerRetransmitTimeout.since (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))) = ok el →
        el.val = now.val - c.incarnation.retrans.retry_since.val := by
    intro el h
    obtain ⟨r, hr, hrv⟩ := TcpLayerTier1.sub0_eq now
      (TcpLayerRetransmitTimeout.since (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)))
    rw [Library.ok_inj (h.symm.trans hr), hrv, since_syn c huna']
  have hsu : TcpLayerRetransmitTimeout.synUnacked (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) = true :=
    decide_eq_true huna'
  obtain ⟨c', hrun⟩ :=
    TcpLayerRetransmitTimeoutOk.retransmit_timeout_ok bR bM eR eM c now hvalid hbnd hcg.1
  refine ⟨c', hrun, ?_⟩
  rw [hrow1]
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect bR bM eR eM c now c').mp hrun with
  | listen clear elapsed r2 synRcvd back listen =>
    obtain rfl := Library.ok_inj (clear.symm.trans hcl)
    have hR2 : SynR2Due c now := (r2Due_syn c huna' now _ (hElapsed elapsed)).mp r2
    have backs : TcpLayerReturnsToListen.returnsToListen c = true :=
      Library.ok_inj ((TcpLayerReturnsToListen.returns_to_listen_eq bR bM eR eM _).symm.trans back)
    have passive := (TcpLayerReturnsToListen.returnsToListen_iff c).mp backs
    refine ⟨fun _ => ⟨fun _ _ => ?_, fun h => h.elim (fun hs => ?_) (fun h1 => absurd passive h1)⟩,
      fun h => absurd hR2 h, fun h => absurd hR2 h⟩
    · rw [hadv] at listen
      exact listen
    · have h := synRcvd.symm.trans hs
      cases h
  | @close _ _ _ _ sb ea sa clear elapsed r2 stays notBack
      sendClear earlyClear sackedClear closeRow =>
    obtain rfl := Library.ok_inj (clear.symm.trans hcl)
    have hR2 : SynR2Due c now := (r2Due_syn c huna' now _ (hElapsed elapsed)).mp r2
    obtain rfl := Library.ok_inj
      (stays.symm.trans (TcpLayerReturnsToListen.returns_to_listen_eq bR bM eR eM _))
    obtain ⟨rs, row', -, run, shape, -, hprev, hftw, -⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec bR bM eR eM
        (TcpLayerRetransmitTimeout.aborted
          (TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))) sb ea sa)
    obtain rfl := Library.ok_inj (closeRow.symm.trans run)
    rw [TcpEffect.ring_clear_eq] at sendClear
    rw [TcpEffect.runs_clear_eq] at earlyClear sackedClear
    obtain rfl := Library.ok_inj sendClear
    obtain rfl := Library.ok_inj earlyClear
    obtain rfl := Library.ok_inj sackedClear
    refine ⟨fun _ => ⟨fun hs hp => ?_, fun _ => ⟨rs, hftw, hprev, ?_⟩⟩,
      fun h => absurd hR2 h, fun h => absurd hR2 h⟩
    · have stayed : (TcpLayerStateRead.synReceived c.incarnation.state &&
          TcpLayerReturnsToListen.returnsToListen c) = false := notBack
      rw [show c.incarnation.state = .SynReceived from hs,
        (TcpLayerReturnsToListen.returnsToListen_iff c).mpr hp] at stayed
      exact absurd stayed (by decide)
    · rw [shape, hadv]
      have owes : TcpLayerTopCloseSpec.resetOwes c.reset = false := by rw [hrst']; rfl
      have named (r : conn.Conn B E) (h : TcpLayerTopCloseSpec.resetOwes r.reset = false) :
          ({ TcpLayerTopCloseSpec.closedRow r with reopen := rs } : conn.Conn B E) =
            { TcpLayerTopCloseSpec.closedRow r with owes := false, reopen := rs } :=
        congrArg (fun o => ({ TcpLayerTopCloseSpec.closedRow r with owes := o, reopen := rs } : conn.Conn B E)) h
      exact named _ owes
  | waitingFirst clear elapsed notR2 waiting backoff =>
    -- No R2, nothing past the SYN in flight: the timer backs off.
    obtain rfl := Library.ok_inj (clear.symm.trans hcl)
    have hnR2 : ¬ SynR2Due c now := fun h =>
      Bool.false_ne_true (notR2.symm.trans ((r2Due_syn c huna' now _ (hElapsed elapsed)).mpr h))
    have hfl : c.incarnation.send.max = c.incarnation.send.una := waiting
    rw [hadv, hsu] at backoff
    obtain ⟨rtt1, hrtt1, hrtt1_eq⟩ :=
      ok_of_spec (RttProofs.tcp_expire_spec c.incarnation.rtt_config c.incarnation.rtt true hvalid hbnd)
    have hrtt1_bnd : (RttProofs.tcp rtt1).Bounded := by
      rw [hrtt1_eq]; exact RttSpec.FiniteTcp.expire_bounded ⟨RttProofs.config c.rtt_config, hvalid⟩ _ true hbnd
    obtain ⟨rto, hrto, hrto_v⟩ := TcpEffect.rto_ms_exists bR bM eR eM
      ({ R1x with
        incarnation.rtt := rtt1,
        incarnation.congestion.recover := c.incarnation.send.iss,
        incarnation.send_cold.sack_dups := 0#u8,
        incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil c.send true } : conn.Conn B E)
    let armed : conn.Conn B E := { R1x with
      incarnation.rtt := rtt1,
      incarnation.congestion.recover := c.incarnation.send.iss,
      incarnation.send_cold.sack_dups := 0#u8,
      incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil c.send true,
      incarnation.timers := { c.timers with retransmit := core.num.U64.saturating_add now rto },
      incarnation.cold_mask := TcpEffect.backoffColdMask R1x,
      incarnation.keep_alive_owed := conn.KeepAlive.No }
    obtain ⟨idleOn, hIdleOn⟩ := TcpLayerTopHandshakeRowSpecs.idle_on_spec bR bM eR eM armed
    obtain ⟨idleAt, wakeAt, hArm, hIdleAt, -⟩ :=
      TcpLayerTopCloseArriveSpec.arm_idle_general_spec bR bM eR eM armed
    let finish : conn.Conn B E :=
      if idleOn then { armed with
        incarnation.timers := { armed.timers with idle := idleAt, wake := wakeAt },
        incarnation.keep_alive_at := TcpLayerTopCloseArriveSpec.keepAliveVal armed,
        incarnation.user_timeout_at := TcpLayerTopCloseArriveSpec.userTimeoutVal armed }
      else armed
    have hfin : output.Conn.backoff_waiting_first bR bM eR eM R1x now true = ok finish := by
      rw [TcpEffect.backoff_waiting_first_eq]
      apply bind_ok_congr (a := rtt1)
      · simpa [huna'] using hrtt1
      apply bind_ok_congr (a := rto)
      · exact hrto
      have armed_eq : TcpEffect.backoffArmed R1x now true rtt1 rto = armed := by
        dsimp only [TcpEffect.backoffArmed, armed, TcpEffect.backoffReducedUntil]
        rw [show R1x.incarnation.send.una = c.incarnation.send.iss from huna']
      rw [armed_eq]
      change (do
        let b ← alive.Conn.idle_on bR bM eR eM armed
        if b then do
          let s1 ← alive.Conn.arm_idle bR bM eR eM armed
          let b1 ← seq.reached s1.incarnation.keep_alive_at now
          if b1 then do
            let s2 ← alive.Conn.owe_keep_alive bR bM eR eM s1 now
            alive.Conn.arm_idle bR bM eR eM s2
          else ok s1
        else ok armed) = ok finish
      rw [TcpLayerTopTimersBackoffIdle.backoff_idle_tail_ineligible bR bM eR eM armed now rfl
        (by
          change ¬ (c.incarnation.state = _ ∨ c.incarnation.state = _ ∨ c.incarnation.state = _)
          rcases hsyn with h | h <;> (change c.incarnation.state = _ at h; rw [h]) <;> simp)]
      rw [hIdleOn, bind_ok]
      cases idleOn <;> simp [finish, hArm]
    obtain rfl := Library.ok_inj (hfin.symm.trans backoff)
    refine ⟨fun h => absurd h hnR2, fun _ _ => ?_, fun _ hne => absurd hfl hne⟩
    refine ⟨rtt1, rto, hrtt1_eq, hrtt1_bnd, hrto_v, ?_⟩
    cases idleOn
    · exact ⟨_, _, _, _, id, rfl⟩
    · exact ⟨_, _, _, _, fun _ => hIdleAt, rfl⟩
  | @retransmit _ x _ _ st en red un rto sa _ cwr cg cc t clear elapsed notR2 outstanding
      sackedClear _ _ cut refresh expire _ rtoMs rearm =>
    -- No R2, the SYN in flight: the full timeout.
    obtain rfl := Library.ok_inj (clear.symm.trans hcl)
    have hnR2 : ¬ SynR2Due c now := fun h =>
      Bool.false_ne_true (notR2.symm.trans ((r2Due_syn c huna' now _ (hElapsed elapsed)).mpr h))
    have hz := zeroWindow_syn c huna'
    obtain ⟨hmss1, hcwnd1, hrec1, hrcv1, hcwr, rfl⟩ :
        cg.mss = c.incarnation.congestion.mss ∧ cg.cwnd = c.incarnation.congestion.mss ∧
        cg.recovery = congestion.Recovery.Timeout ∧
        cg.recover.val = c.incarnation.send.max.val - 1 ∧
        cwr = TcpLayerRetransmitTimeout.cwrOwed (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) ∧
        red = c.incarnation.send.max := by
      have hclosed : ∀ g, TcpLayerRetransmitTimeout.closedCut
          (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) g = g := by
        intro g
        unfold TcpLayerRetransmitTimeout.closedCut
        rw [hz]
        rfl
      cases cut with
      | probe probing _ =>
        unfold TcpLayerRetransmitTimeout.probeOnly at probing
        rw [hz] at probing
        exact absurd probing (by simp)
      | @reno fl _ _ _ _ timeout =>
        obtain ⟨cg1, hcg1, hcwnd1, hmss1, -, hrec1, hrcv1, -⟩ :=
          TcpLayerTopTimersTickRto.congestion_timeout_spec
            (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)).incarnation.congestion fl
            (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)).incarnation.send.max
            (TcpLayerRetransmitTimeout.unaResent (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))) hcg.1
        obtain rfl := Library.ok_inj (timeout.symm.trans hcg1)
        rw [hclosed]
        exact ⟨hmss1, hcwnd1, hrec1, hrcv1, rfl, rfl⟩
      | @cubic fl _ _ _ _ _ timeout =>
        obtain ⟨cg1, cb1, hcg1, hcwnd1, hmss1, -, hrec1, hrcv1, -⟩ :=
          TcpLayerTopTimersTickRto.congestion_cubic_timeout_spec
            (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)).incarnation.congestion
            (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)).incarnation.cc.cubic fl
            (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)).incarnation.send.max
            (TcpLayerRetransmitTimeout.unaResent (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))) hcg.1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (timeout.symm.trans hcg1))
        rw [hclosed]
        exact ⟨hmss1, hcwnd1, hrec1, hrcv1, rfl, rfl⟩
    have hwf1 : seq.CYCLE.val < c.send.max.val → c.send.max.val < seq.LIMIT.val →
        CongestionWf cg cc.cubic := by
      intro hlo hhi
      have hm : cg.mss.val ≤ 65535 := by rw [hmss1]; exact hcg.1
      have hlo' : seq.CYCLE.val < c.incarnation.send.max.val := hlo
      have hhi' : c.incarnation.send.max.val < seq.LIMIT.val := hhi
      exact ⟨hm, by omega, by omega⟩
    have hnext : TcpLayerRetransmitTimeout.nextFrom (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) x =
        x.incarnation.send.iss := by
      unfold TcpLayerRetransmitTimeout.nextFrom
      exact ite_eq_left huna'
    have hres : TcpLayerRetransmitTimeout.resendOf (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) un =
        conn.Resend.No := by
      unfold TcpLayerRetransmitTimeout.resendOf
      rw [hz]
      rfl
    obtain ⟨rto1, hrto1, hrto1_v⟩ := TcpEffect.rto_ms_exists bR bM eR eM
      (TcpLayerRetransmitTimeout.armed (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) x t un)
    obtain rfl := Library.ok_inj (rtoMs.symm.trans hrto1)
    obtain ⟨m1, hm1, hm1_def⟩ := refresh_cold_mask_spec bR bM eR eM
      (TcpLayerRetransmitTimeout.cutRow (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) sa st en cg cwr c.incarnation.send.max cc)
    have hcms1 := refresh_cold_mask_sound bR bM eR eM _ m1 hm1

    obtain rfl := Library.ok_inj (refresh.symm.trans hm1)
    rw [TcpEffect.runs_clear_eq] at sackedClear
    obtain rfl := Library.ok_inj sackedClear
    obtain ⟨rtt1, hrtt1, hrtt1_eq⟩ :=
      ok_of_spec (RttProofs.tcp_expire_spec c.incarnation.rtt_config c.incarnation.rtt true hvalid hbnd)
    have hrtt1_bnd : (RttProofs.tcp rtt1).Bounded := by
      rw [hrtt1_eq]; exact RttSpec.FiniteTcp.expire_bounded ⟨RttProofs.config c.rtt_config, hvalid⟩ _ true hbnd
    rw [hsu] at expire
    obtain rfl := Library.ok_inj (expire.symm.trans hrtt1)
    unfold TcpLayerRetransmitTimeout.cutRow TcpLayerRetransmitTimeout.probed at hcms1 hm1_def
    rw [hadv] at hcms1 hm1_def
    have hon : c.agreed.ecn = .On → cwr = true := fun on => by
      have on' : c.incarnation.agreed.ecn = .On := on
      rw [hcwr]
      simp [TcpLayerRetransmitTimeout.cwrOwed, TcpLayerRetransmitTimeout.ecnOn,
        TcpLayerTopTimersTickRto.clearLimitedTransmit, on']
    have hoff : c.agreed.ecn = .Off → cwr = c.ecn.cwr_owed := fun off => by
      have off' : c.incarnation.agreed.ecn = .Off := off
      rw [hcwr]
      simp [TcpLayerRetransmitTimeout.cwrOwed, TcpLayerRetransmitTimeout.ecnOn,
        TcpLayerTopTimersTickRto.clearLimitedTransmit, off']
    have hrearm_cases :
        (TcpEffect.halfOpenPassive c = true ∧ c.idle = .On →
          c'.keep_alive_at = seq.FAR ∧
          c'.user_timeout_at.val = userTimeoutDeadline c' ∧
          c'.timers.idle = c'.user_timeout_at) ∧
        (¬ (TcpEffect.halfOpenPassive c = true ∧ c.idle = .On) →
          c'.timers.idle = c.timers.idle ∧
          c'.keep_alive_at = c.keep_alive_at ∧
          c'.user_timeout_at = c.user_timeout_at) := by
      cases rearm with
      | keep stays =>
        let r_re := TcpLayerRetransmitTimeout.rearmed
          (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))
          { TcpLayerRetransmitTimeout.cutRow (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))
              { c.sacked with len := 0#usize, dropped := 0#u64 } st en cg cwr c.incarnation.send.max cc with incarnation.cold_mask := m1 }
          t un now rto
        have hnot : ¬ (TcpEffect.halfOpenPassive c = true ∧ c.idle = .On) := by
          intro ⟨hho, hid⟩
          have hb : (TcpEffect.halfOpenPassive r_re && TcpLayerIdleOn.idleOn r_re) = true := by
            simp only [Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · simpa [r_re, TcpEffect.halfOpenPassive, TcpEffect.inSynReceived,
                TcpLayerReturnsToListen.returnsToListen, TcpLayerReturnsToListen.openedPassive,
                TcpLayerReturnsToListen.noFin, TcpLayerRetransmitTimeout.rearmed,
                TcpLayerRetransmitTimeout.cutRow, TcpLayerRetransmitTimeout.probed, hadv, R1x] using hho
            · have hid' : c.incarnation.idle = .On := hid
              simp [r_re, TcpLayerIdleOn.idleOn, TcpLayerRetransmitTimeout.rearmed,
                TcpLayerRetransmitTimeout.cutRow, TcpLayerRetransmitTimeout.probed, hadv, R1x, hid']
          change (TcpEffect.halfOpenPassive r_re && TcpLayerIdleOn.idleOn r_re) = false at stays
          rw [hb] at stays; cases stays
        exact ⟨fun h => absurd h hnot, fun _ => ⟨rfl, rfl, rfl⟩⟩
      | arm resumes arm =>
        rw [TcpEffect.arm_idle_eq] at arm
        obtain rfl := Library.ok_inj arm
        simp only [Bool.and_eq_true] at resumes
        have hho_c : TcpEffect.halfOpenPassive c = true := by
          simpa [TcpEffect.halfOpenPassive, TcpEffect.inSynReceived,
            TcpLayerReturnsToListen.returnsToListen, TcpLayerReturnsToListen.openedPassive,
            TcpLayerReturnsToListen.noFin, TcpLayerRetransmitTimeout.rearmed,
            TcpLayerRetransmitTimeout.cutRow, TcpLayerRetransmitTimeout.probed, hadv, R1x] using resumes.1
        have hid_c : c.idle = .On := by
          have h := resumes.2
          simp only [TcpLayerIdleOn.idleOn, TcpLayerRetransmitTimeout.rearmed,
            TcpLayerRetransmitTimeout.cutRow, TcpLayerRetransmitTimeout.probed,
            hadv, R1x, TcpLayerTopTimersTickRto.clearLimitedTransmit,
            TcpLayerRetransmitTimeout.retransmitCancelled] at h
          cases hi : c.incarnation.idle with
          | Off => simp [hi] at h
          | On => exact hi
        refine ⟨fun _ => ?_, fun hn => absurd ⟨hho_c, hid_c⟩ hn⟩
        have hst_sr : c.incarnation.state = .SynReceived := ((TcpEffect.halfOpenPassive_iff c).mp hho_c).1
        let r_re := TcpEffect.marked false (TcpLayerRetransmitTimeout.rearmed
          (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))
          { TcpLayerRetransmitTimeout.cutRow (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))
              { c.sacked with len := 0#usize, dropped := 0#u64 } st en cg cwr c.incarnation.send.max cc with incarnation.cold_mask := m1 }
          t un now rto)
        have hst_re : r_re.incarnation.state = .SynReceived := by
          simp only [r_re, TcpEffect.marked, TcpLayerRetransmitTimeout.rearmed, TcpLayerRetransmitTimeout.cutRow,
            TcpLayerRetransmitTimeout.probed, hadv, R1x, hst_sr]
        have hka : TcpEffect.keepAliveAt r_re = seq.FAR := by
          simp only [TcpEffect.keepAliveAt, TcpEffect.keepAliveDue, TcpEffect.eligibleFlag, hst_re]
          split <;> simp
        have hidle_eq : TcpEffect.idleAt r_re = TcpEffect.userTimeoutAt r_re := by
          unfold TcpEffect.idleAt
          rw [hka]
          apply UScalar.eq_of_val_eq
          rw [TcpEffect.lesser_val]
          have := TcpLayerTopTimersTickRow.u64_val_le_far (TcpEffect.userTimeoutAt r_re)
          omega
        have hut_val : (TcpEffect.userTimeoutAt r_re).val = userTimeoutDeadline (TcpEffect.armed r_re) :=
          TcpLayerTopTimersTickRow.userTimeoutAt_val_eq r_re
            (fun _ => by change c.incarnation.send.iss.val ≤ c.incarnation.send.una.val; rw [huna'])
        exact ⟨hka, hut_val, hidle_eq⟩
    refine ⟨fun h => absurd h hnR2, fun _ h => absurd h outstanding, fun _ _ => ?_⟩
    have hrc1 := hrearm_cases.1
    have hrc2 := hrearm_cases.2
    have hbody_re :
        let r0 := TcpLayerRetransmitTimeout.rearmed
          (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))
          { TcpLayerRetransmitTimeout.cutRow (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))
              { c.sacked with len := 0#usize, dropped := 0#u64 } st en cg cwr c.incarnation.send.max cc with incarnation.cold_mask := m1 }
          t un now rto
        r0.state = c.state ∧ r0.owes = c.owes ∧ r0.ack_owed = c.ack_owed ∧ r0.changed = c.changed ∧
        r0.nagle = c.nagle ∧ r0.idle = c.idle ∧ r0.resend = conn.Resend.No ∧
        r0.keep_alive_owed = c.keep_alive_owed ∧ r0.ts_recent = c.ts_recent ∧
        (r0.cold_mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) ∧
        ColdMaskSound r0 ∧
        r0.has_rx_ack_window = c.has_rx_ack_window ∧ r0.last_rx_ack_window = c.last_rx_ack_window ∧
        r0.now = c.now ∧ r0.last_ack_sent = c.last_ack_sent ∧ r0.last_send = c.last_send ∧
        r0.ack_delay_ms = c.ack_delay_ms ∧ r0.ends = c.ends ∧
        r0.tx_base_sum = c.tx_base_sum ∧ r0.tx_max_len = c.tx_max_len ∧ r0.agreed = c.agreed ∧
        r0.timers.persist = seq.FAR ∧ r0.timers.time_wait = c.timers.time_wait ∧
        r0.timers.ack = c.timers.ack ∧
        r0.timers.retransmit.val = min (now.val + min (RttProofs.tcp r0.rtt).rto seq.FAR.val) U64.max ∧
        r0.send = { c.send with next := c.send.iss } ∧ r0.recv = c.recv ∧
        r0.send_buffer = c.send_buffer ∧ r0.recv_buffer = c.recv_buffer ∧ r0.early = c.early ∧
        r0.tw_at_far = c.tw_at_far ∧
        (seq.CYCLE.val < c.send.max.val → c.send.max.val < seq.LIMIT.val →
          CongestionWf r0.congestion r0.cc.cubic) ∧
        r0.congestion.mss = c.congestion.mss ∧ r0.congestion.cwnd = c.congestion.mss ∧
        r0.congestion.recovery = congestion.Recovery.Timeout ∧
        (RttProofs.tcp r0.rtt).Bounded ∧
        RttProofs.tcp r0.rtt = RttSpec.FiniteTcp.expire ⟨RttProofs.config c.rtt_config, hvalid⟩ (RttProofs.tcp c.rtt) true ∧
        r0.rtt_config = c.rtt_config ∧ r0.opened = c.opened ∧ r0.isn = c.isn ∧
        r0.probes_unanswered = c.probes_unanswered ∧ r0.probe_answered = c.probe_answered ∧
        r0.bound = c.bound ∧ r0.reset = c.reset ∧ r0.keep_alive_ms = c.keep_alive_ms ∧
        r0.user_timeout_ms = c.user_timeout_ms ∧ r0.last_heard = c.last_heard ∧
        r0.keep_alive_from = c.keep_alive_from ∧ r0.retrans.retry_since = c.retrans.retry_since ∧
        r0.generation = c.generation ∧ r0.retrans.retransmissions = synCount c ∧
        r0.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ r0.retrans.una_since = c.retrans.una_since ∧
        r0.retrans.probe_since = c.retrans.probe_since ∧ r0.karn.active = false ∧
        r0.tos = c.tos ∧ r0.hop_limit = c.hop_limit ∧ r0.challenge = c.challenge ∧
        r0.reopen = c.reopen ∧ r0.ecn.enabled = c.ecn.enabled ∧ r0.ecn.ece_owed = c.ecn.ece_owed ∧
        r0.ecn.timer_hold = false ∧
        (c.agreed.ecn = .On → r0.ecn.cwr_owed = true ∧ r0.ecn.reduced_until = c.send.max) ∧
        (c.agreed.ecn = .Off → r0.ecn.cwr_owed = c.ecn.cwr_owed ∧ r0.ecn.reduced_until = c.send.max) ∧
        r0.sacked = { c.sacked with len := 0#usize, dropped := 0#u64 } ∧
        r0.recv_cold = c.recv_cold ∧ r0.settings = c.settings ∧
        r0.offer_timestamps = c.offer_timestamps ∧ r0.reports.close = c.reports.close ∧
        r0.reports.urgent = c.reports.urgent ∧ r0.reports.urgent_remaining = c.reports.urgent_remaining ∧
        r0.reports.icmp = c.reports.icmp ∧
        r0.retrans.r1_advised = (if synR1Fire c then true else c.retrans.r1_advised) ∧
        r0.retrans.negative_advice_owed = (if synR1Fire c then true else c.retrans.negative_advice_owed) ∧
        r0.reports.r1 = (if synR1On c then true else c.reports.r1) ∧
        r0.reports.pending = (if synR1On c then true else c.reports.pending) := by
      dsimp only
      unfold TcpLayerRetransmitTimeout.rearmed
      rw [hnext, hres]
      unfold TcpLayerRetransmitTimeout.cutRow TcpLayerRetransmitTimeout.probed
      rw [hadv]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm1_def.trans hcm1_def, hcms1,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, by dsimp only; rw [sat_add_val, hrto1_v]; rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, hwf1, hmss1, hcwnd1, hrec1, hrtt1_bnd, hrtt1_eq, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        (fun on => ⟨hon on, rfl⟩), (fun off => ⟨hoff off, rfl⟩),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hlift : ∀ (y : conn.Conn B E),
        (y.state = c.state ∧ y.owes = c.owes ∧ y.ack_owed = c.ack_owed ∧ y.changed = c.changed ∧
        y.nagle = c.nagle ∧ y.idle = c.idle ∧ y.resend = conn.Resend.No ∧
        y.keep_alive_owed = c.keep_alive_owed ∧ y.ts_recent = c.ts_recent ∧
        (y.cold_mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) ∧
        ColdMaskSound y ∧
        y.has_rx_ack_window = c.has_rx_ack_window ∧ y.last_rx_ack_window = c.last_rx_ack_window ∧
        y.now = c.now ∧ y.last_ack_sent = c.last_ack_sent ∧ y.last_send = c.last_send ∧
        y.ack_delay_ms = c.ack_delay_ms ∧ y.ends = c.ends ∧
        y.tx_base_sum = c.tx_base_sum ∧ y.tx_max_len = c.tx_max_len ∧ y.agreed = c.agreed ∧
        y.timers.persist = seq.FAR ∧ y.timers.time_wait = c.timers.time_wait ∧
        y.timers.ack = c.timers.ack ∧
        y.timers.retransmit.val = min (now.val + min (RttProofs.tcp y.rtt).rto seq.FAR.val) U64.max ∧
        y.send = { c.send with next := c.send.iss } ∧ y.recv = c.recv ∧
        y.send_buffer = c.send_buffer ∧ y.recv_buffer = c.recv_buffer ∧ y.early = c.early ∧
        y.tw_at_far = c.tw_at_far ∧
        (seq.CYCLE.val < c.send.max.val → c.send.max.val < seq.LIMIT.val →
          CongestionWf y.congestion y.cc.cubic) ∧
        y.congestion.mss = c.congestion.mss ∧ y.congestion.cwnd = c.congestion.mss ∧
        y.congestion.recovery = congestion.Recovery.Timeout ∧
        (RttProofs.tcp y.rtt).Bounded ∧
        RttProofs.tcp y.rtt = RttSpec.FiniteTcp.expire ⟨RttProofs.config c.rtt_config, hvalid⟩ (RttProofs.tcp c.rtt) true ∧
        y.rtt_config = c.rtt_config ∧ y.opened = c.opened ∧ y.isn = c.isn ∧
        y.probes_unanswered = c.probes_unanswered ∧ y.probe_answered = c.probe_answered ∧
        y.bound = c.bound ∧ y.reset = c.reset ∧ y.keep_alive_ms = c.keep_alive_ms ∧
        y.user_timeout_ms = c.user_timeout_ms ∧ y.last_heard = c.last_heard ∧
        y.keep_alive_from = c.keep_alive_from ∧ y.retrans.retry_since = c.retrans.retry_since ∧
        y.generation = c.generation ∧ y.retrans.retransmissions = synCount c ∧
        y.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ y.retrans.una_since = c.retrans.una_since ∧
        y.retrans.probe_since = c.retrans.probe_since ∧ y.karn.active = false ∧
        y.tos = c.tos ∧ y.hop_limit = c.hop_limit ∧ y.challenge = c.challenge ∧
        y.reopen = c.reopen ∧ y.ecn.enabled = c.ecn.enabled ∧ y.ecn.ece_owed = c.ecn.ece_owed ∧
        y.ecn.timer_hold = false ∧
        (c.agreed.ecn = .On → y.ecn.cwr_owed = true ∧ y.ecn.reduced_until = c.send.max) ∧
        (c.agreed.ecn = .Off → y.ecn.cwr_owed = c.ecn.cwr_owed ∧ y.ecn.reduced_until = c.send.max) ∧
        y.sacked = { c.sacked with len := 0#usize, dropped := 0#u64 } ∧
        y.recv_cold = c.recv_cold ∧ y.settings = c.settings ∧
        y.offer_timestamps = c.offer_timestamps ∧ y.reports.close = c.reports.close ∧
        y.reports.urgent = c.reports.urgent ∧ y.reports.urgent_remaining = c.reports.urgent_remaining ∧
        y.reports.icmp = c.reports.icmp ∧
        y.retrans.r1_advised = (if synR1Fire c then true else c.retrans.r1_advised) ∧
        y.retrans.negative_advice_owed = (if synR1Fire c then true else c.retrans.negative_advice_owed) ∧
        y.reports.r1 = (if synR1On c then true else c.reports.r1) ∧
        y.reports.pending = (if synR1On c then true else c.reports.pending)) →
        ∀ z, (z = y ∨ z = TcpEffect.armed (TcpEffect.marked false y)) →
        (TcpEffect.halfOpenPassive c = true ∧ c.idle = .On →
          z.keep_alive_at = seq.FAR ∧
          z.user_timeout_at.val = userTimeoutDeadline z ∧
          z.timers.idle = z.user_timeout_at) →
        (¬ (TcpEffect.halfOpenPassive c = true ∧ c.idle = .On) →
          z.timers.idle = c.timers.idle ∧
          z.keep_alive_at = c.keep_alive_at ∧
          z.user_timeout_at = c.user_timeout_at) →
        z.state = c.state ∧ z.owes = c.owes ∧ z.ack_owed = c.ack_owed ∧ z.changed = c.changed ∧
        z.nagle = c.nagle ∧ z.idle = c.idle ∧ z.resend = conn.Resend.No ∧
        z.keep_alive_owed = c.keep_alive_owed ∧ z.ts_recent = c.ts_recent ∧
        ((z.cold_mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) ∨
          (z.cold_mask &&& conn.COLD_DEFERRED) = 0#u8) ∧
        ColdMaskSound z ∧
        z.has_rx_ack_window = c.has_rx_ack_window ∧ z.last_rx_ack_window = c.last_rx_ack_window ∧
        z.now = c.now ∧ z.last_ack_sent = c.last_ack_sent ∧ z.last_send = c.last_send ∧
        z.ack_delay_ms = c.ack_delay_ms ∧ z.ends = c.ends ∧
        z.tx_base_sum = c.tx_base_sum ∧ z.tx_max_len = c.tx_max_len ∧ z.agreed = c.agreed ∧
        z.timers.persist = seq.FAR ∧ z.timers.time_wait = c.timers.time_wait ∧
        z.timers.ack = c.timers.ack ∧
        (TcpEffect.halfOpenPassive c = true ∧ c.idle = .On →
          z.keep_alive_at = seq.FAR ∧
          z.user_timeout_at.val = userTimeoutDeadline z ∧
          z.timers.idle = z.user_timeout_at) ∧
        (¬ (TcpEffect.halfOpenPassive c = true ∧ c.idle = .On) →
          z.timers.idle = c.timers.idle ∧
          z.keep_alive_at = c.keep_alive_at ∧
          z.user_timeout_at = c.user_timeout_at) ∧
        z.timers.retransmit.val = min (now.val + min (RttProofs.tcp z.rtt).rto seq.FAR.val) U64.max ∧
        z.send = { c.send with next := c.send.iss } ∧ z.recv = c.recv ∧
        z.send_buffer = c.send_buffer ∧ z.recv_buffer = c.recv_buffer ∧ z.early = c.early ∧
        z.tw_at_far = c.tw_at_far ∧
        (seq.CYCLE.val < c.send.max.val → c.send.max.val < seq.LIMIT.val →
          CongestionWf z.congestion z.cc.cubic) ∧
        z.congestion.mss = c.congestion.mss ∧ z.congestion.cwnd = c.congestion.mss ∧
        z.congestion.recovery = congestion.Recovery.Timeout ∧
        (RttProofs.tcp z.rtt).Bounded ∧
        RttProofs.tcp z.rtt = RttSpec.FiniteTcp.expire ⟨RttProofs.config c.rtt_config, hvalid⟩ (RttProofs.tcp c.rtt) true ∧
        z.rtt_config = c.rtt_config ∧ z.opened = c.opened ∧ z.isn = c.isn ∧
        z.probes_unanswered = c.probes_unanswered ∧ z.probe_answered = c.probe_answered ∧
        z.bound = c.bound ∧ z.reset = c.reset ∧ z.keep_alive_ms = c.keep_alive_ms ∧
        z.user_timeout_ms = c.user_timeout_ms ∧ z.last_heard = c.last_heard ∧
        z.keep_alive_from = c.keep_alive_from ∧ z.retrans.retry_since = c.retrans.retry_since ∧
        z.generation = c.generation ∧ z.retrans.retransmissions = synCount c ∧
        z.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ z.retrans.una_since = c.retrans.una_since ∧
        z.retrans.probe_since = c.retrans.probe_since ∧ z.karn.active = false ∧
        z.tos = c.tos ∧ z.hop_limit = c.hop_limit ∧ z.challenge = c.challenge ∧
        z.reopen = c.reopen ∧ z.ecn.enabled = c.ecn.enabled ∧ z.ecn.ece_owed = c.ecn.ece_owed ∧
        z.ecn.timer_hold = false ∧
        (c.agreed.ecn = .On → z.ecn.cwr_owed = true ∧ z.ecn.reduced_until = c.send.max) ∧
        (c.agreed.ecn = .Off → z.ecn.cwr_owed = c.ecn.cwr_owed ∧ z.ecn.reduced_until = c.send.max) ∧
        z.sacked = { c.sacked with len := 0#usize, dropped := 0#u64 } ∧
        z.recv_cold = c.recv_cold ∧ z.settings = c.settings ∧
        z.offer_timestamps = c.offer_timestamps ∧ z.reports.close = c.reports.close ∧
        z.reports.urgent = c.reports.urgent ∧ z.reports.urgent_remaining = c.reports.urgent_remaining ∧
        z.reports.icmp = c.reports.icmp ∧
        z.retrans.r1_advised = (if synR1Fire c then true else c.retrans.r1_advised) ∧
        z.retrans.negative_advice_owed = (if synR1Fire c then true else c.retrans.negative_advice_owed) ∧
        z.reports.r1 = (if synR1On c then true else c.reports.r1) ∧
        z.reports.pending = (if synR1On c then true else c.reports.pending) := by
      intro y hb z hz h1 h2
      rcases hb with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, frest⟩
      rcases hz with rfl | rfl
      · exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, Or.inl f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, h1, h2, frest⟩
      · have clear : ((TcpEffect.armed (TcpEffect.marked false y)).cold_mask &&& conn.COLD_DEFERRED) = 0#u8 := by
          apply UScalar.eq_of_val_eq
          rw [UScalar.val_and]
          exact TcpEffect.cold_clear y.incarnation.cold_mask
        have sound : ColdMaskSound (TcpEffect.armed (TcpEffect.marked false y)) := by
          refine ⟨fun h => ?_, fun h => ?_⟩
          · change ((y.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
            rw [TcpEffect.cold_clear_and _ _ (by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_TX_eq]; decide)]
            exact f11.1 h
          · change ((y.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0
            rw [TcpEffect.cold_clear_and _ _ (by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_RX_eq]; decide)]
            exact f11.2 h
        exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, Or.inr clear, sound, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, h1, h2, frest⟩
    let r_re := TcpLayerRetransmitTimeout.rearmed
      (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))
      { TcpLayerRetransmitTimeout.cutRow (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))
          { c.sacked with len := 0#usize, dropped := 0#u64 } st en cg cwr c.incarnation.send.max cc with incarnation.cold_mask := m1 }
      t un now rto
    have hz_disj : c' = r_re ∨ c' = TcpEffect.armed (TcpEffect.marked false r_re) := by
      cases rearm with
      | keep _ => exact Or.inl rfl
      | arm _ arm => rw [TcpEffect.arm_idle_eq] at arm; exact Or.inr (Library.ok_inj arm).symm
    exact hlift r_re hbody_re c' hz_disj hrc1 hrc2

/-! ## `output.Conn.tick` on `SynSent` / `SynReceived` -/

/-- The R1 bookkeeping reads only the mask, the send-side cold state, the
retransmission record, the reports and the settings. -/
theorem synR1Row_congr {B E : Type} (c d : conn.Conn B E)
    (hcm : d.incarnation.cold_mask = c.incarnation.cold_mask)
    (hrt : d.incarnation.retrans = c.incarnation.retrans)
    (hrep : d.reports = c.reports) (hset : d.settings = c.settings) :
    (synR1Row d).incarnation.cold_mask = (synR1Row c).incarnation.cold_mask ∧
    (synR1Row d).incarnation.retrans = (synR1Row c).incarnation.retrans ∧
    synR1Reports d = synR1Reports c ∧
    synR1Fire d = synR1Fire c ∧ synR1On d = synR1On c ∧ synCount d = synCount c := by
  have hcount : synCount d = synCount c := by simp only [synCount, hrt]
  have hfire : synR1Fire d = synR1Fire c := by simp only [synR1Fire, hcount, hrt]
  have hnew : synR1New d = synR1New c := by simp only [synR1New, hfire, hrt]
  have hon : synR1On d = synR1On c := by simp only [synR1On, hnew, hset]
  have hreps : synR1Reports d = synR1Reports c := by simp only [synR1Reports, hon, hrep]
  have hlc : (TcpLayerTopTimersTickRto.clearLimitedTransmit d).incarnation.cold_mask = (TcpLayerTopTimersTickRto.clearLimitedTransmit c).incarnation.cold_mask := by
    by_cases h : ((c.incarnation.cold_mask &&& conn.COLD_LIMITED) != 0#u8) = true
    · simp only [TcpLayerTopTimersTickRto.clearLimitedTransmit, hcm, h, ↓reduceIte]
    · simp only [TcpLayerTopTimersTickRto.clearLimitedTransmit, hcm, h, ↓reduceIte, Bool.false_eq_true]
  refine ⟨?_, ?_, hreps, hfire, hon, hcount⟩
  · change (if synR1New d then (TcpLayerTopTimersTickRto.clearLimitedTransmit d).incarnation.cold_mask ||| conn.COLD_RX
        else (TcpLayerTopTimersTickRto.clearLimitedTransmit d).incarnation.cold_mask) =
      if synR1New c then (TcpLayerTopTimersTickRto.clearLimitedTransmit c).incarnation.cold_mask ||| conn.COLD_RX
        else (TcpLayerTopTimersTickRto.clearLimitedTransmit c).incarnation.cold_mask
    rw [hnew, hlc]
  · simp only [synR1Row, hrt, hcount, hfire]

end TcpLayerTopHandshakeTickSpecs
