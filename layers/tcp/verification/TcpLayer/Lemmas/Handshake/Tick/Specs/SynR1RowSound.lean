import FictionetLayerTcp
import TcpLayer.Effect.Ring.Clear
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
import TcpLayer.Effect.Conn.ReopenStateHasSaved
import TcpLayer.Effect.Output.BackoffWaitingFirst
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Arrive.RestoreTimeWaitAt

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

/-- The row after the R1 bookkeeping of `retransmit_timeout`. -/
def synR1Row {B E : Type} (c : conn.Conn B E) : conn.Conn B E :=
  { limitedCleared c with
    incarnation.cold_mask := if synR1New c then (limitedCleared c).incarnation.cold_mask ||| conn.COLD_RX
      else (limitedCleared c).incarnation.cold_mask,
    incarnation.retrans := { c.incarnation.retrans with
      retransmissions := synCount c,
      r1_advised := if synR1Fire c then true else c.incarnation.retrans.r1_advised,
      negative_advice_owed := if synR1Fire c then true else c.incarnation.retrans.negative_advice_owed },
    reports := synR1Reports c }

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

/-! ## `output.Conn.retransmit_timeout` on `SynSent` / `SynReceived` -/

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
        (c.state = .SynReceived → c.reopen.from_tw = true → c.reopen.saved.isSome = true →
          ∃ c_tw : conn.Conn B E,
            arrive.Conn.restore_time_wait bR bM eR eM (synR1Row c) = ok c_tw ∧
            (do
              let b4 ← conn.Conn.time_wait_due bR bM eR eM c_tw now
              if b4 then
                arrive.Conn.close_row bR bM eR eM
                  { c_tw with reports := { c_tw.reports with close := conn.CloseReport.Normal, pending := true } }
              else ok c_tw) = ok c') ∧
        (c.state = .SynReceived → ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) →
          c.opened = .Passive →
          arrive.Conn.listen_again bR bM eR eM (synR1Row c) = ok c') ∧
        (c.state = .SynSent ∨
          (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) ∧ c.opened = .Active) →
          ∃ rs : conn.ReopenState,
            rs.from_tw = false ∧ rs.saved = none ∧
            c' = { synR1Row c with
              incarnation.state := .Closed, owes := false, incarnation.ack_owed := false, changed := true,
              incarnation.keep_alive_owed := conn.KeepAlive.No,
              incarnation.cold_mask := (synR1Row c).cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
              incarnation.timers := conn.Timers.NONE,
              incarnation.send := { c.send with fin := .None },
              incarnation.retrans.first_handoff := .None,
              send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
              recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
              early := { c.early with len := 0#usize, dropped := 0#u64 },
              incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
              incarnation.tw_at_far := false,
              reports := { synR1Reports c with close := conn.CloseReport.Aborted, pending := true },
              reopen := rs,
              sacked := { c.sacked with len := 0#usize, dropped := 0#u64 } })) ∧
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
              incarnation.ecn.reduced_until :=
                TcpLayerTier1.waitingFirstReducedUntil c.send true,
              incarnation.keep_alive_owed := conn.KeepAlive.No,
              incarnation.timers := { c.timers with
                retransmit := core.num.U64.saturating_add now rto, idle := idleAt, wake := wakeAt },
              incarnation.keep_alive_at := keepAliveAt,
              incarnation.user_timeout_at := userTimeoutAt }) ∧
      (¬ SynR2Due c now → c.send.max ≠ c.send.una →
        c'.state = c.state ∧
        c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧ c'.changed = c.changed ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.resend = conn.Resend.No ∧
        c'.keep_alive_owed = c.keep_alive_owed ∧ c'.ts_recent = c.ts_recent ∧
        (c'.cold_mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) ∧
        ColdMaskSound c' ∧
        c'.has_rx_ack_window = c.has_rx_ack_window ∧ c'.last_rx_ack_window = c.last_rx_ack_window ∧
        c'.now = c.now ∧ c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.ends = c.ends ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.agreed = c.agreed ∧
        c'.timers.persist = seq.FAR ∧ c'.timers.time_wait = c.timers.time_wait ∧
        c'.timers.ack = c.timers.ack ∧ c'.timers.idle = c.timers.idle ∧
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
        c'.outstanding_since = c.outstanding_since ∧
        c'.keep_alive_at = c.keep_alive_at ∧ c'.user_timeout_at = c.user_timeout_at ∧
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
  let self1 : conn.Conn B E :=
    { c with
      incarnation.cold_mask := m0,
      incarnation.send_cold := { c.incarnation.send_cold with limited_sent := ls0, limited_credit := lc0 } }
  have hcl : conn.Conn.clear_limited_transmit bR bM eR eM c = ok self1 := by
    rw [clear_limited_spec, hL]
  obtain ⟨el, hel, helv⟩ := sub0_spec now c.incarnation.retrans.retry_since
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
      reports := rep1 }
  have hzw : TcpEffect.retransZeroWindow self1 = false := by
    unfold TcpEffect.retransZeroWindow
    simp [self1, huna']
  have hsince : TcpEffect.retransSince self1 = c.incarnation.retrans.retry_since := by
    unfold TcpEffect.retransSince
    simp [hzw, self1]
  have hr2ms : TcpEffect.retransR2Ms self1 = c.incarnation.retrans.r2_syn_ms := by
    unfold TcpEffect.retransR2Ms
    simp [self1, huna']
  have hcounts : TcpEffect.retransCounts self1 = decide (c.incarnation.retrans.retry_since < seq.FAR) := by
    unfold TcpEffect.retransCounts
    simp [hzw, hsince]
  have hcnt : TcpEffect.retransCount self1 = synCount c := by
    unfold TcpEffect.retransCount synCount
    simp [hcounts, self1]
  have hr1 : TcpEffect.retransR1Reached self1 = synR1Fire c := by
    unfold TcpEffect.retransR1Reached synR1Fire
    simp [hzw, hsince, hcnt, self1]
  have hcm : TcpEffect.retransColdMask self1 = cm1 := by
    unfold TcpEffect.retransColdMask
    simp [hr1, synR1New, cm1, self1]
  have hr1a : TcpEffect.retransR1Advised self1 = b1 := by
    unfold TcpEffect.retransR1Advised
    simp [hr1, b1, self1]
  have hna : TcpEffect.retransNegativeAdvice self1 = b2 := by
    unfold TcpEffect.retransNegativeAdvice
    simp [hr1, b2, self1]
  have hrep : TcpEffect.retransReports self1 = rep1 := by
    dsimp only [rep1]
    unfold TcpEffect.retransReports synR1Reports synR1On repOn
    simp only [hr1, synR1New, self1]
    cases c.settings.reports
    · simp
    · simp only [Bool.and_true]; split <;> rfl
  have haged : TcpEffect.retransAged self1 = R1x := by
    simp only [TcpEffect.retransAged, hcm, hcnt, hr1a, hna, hrep]
    rfl
  have hrow1 : synR1Row c = R1x := by
    unfold synR1Row; rw [hL]
  have hcm1_def : (cm1 &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, UScalar.val_and]
    have h := synR1Row_deferred c
    rw [hrow1] at h
    exact h
  rw [hrow1]
  by_cases hR2 : SynR2Due c now
  · -- R2: the connection gives up on the SYN.
    have hR2c : ∀ pab : Bool,
        ((((decide (c.incarnation.retrans.retry_since < seq.FAR) &&
          decide (synCount c > conn.R1_RETRANSMISSIONS)) &&
          decide (c.incarnation.retrans.r2_syn_ms < seq.FAR)) &&
          decide (el ≥ c.incarnation.retrans.r2_syn_ms)) &&
          decide (¬ ((decide (¬ (c.incarnation.send.una = c.incarnation.send.iss)) &&
            decide (c.incarnation.send.window = 0#u64)) && pab) = true)) = true := by
      intro pab
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨hR2.1, hR2.2.1⟩, hR2.2.2.1⟩, ?_⟩, ?_⟩
      · change c.incarnation.retrans.r2_syn_ms.val ≤ el.val
        rw [helv]; exact hR2.2.2.2
      · simp [huna']
    have hr2exp : TcpEffect.retransR2Expired self1 el = true := by
      unfold TcpEffect.retransR2Expired
      rw [hzw, hsince, hcnt, hr2ms]
      simp only [Bool.false_and, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true]
      have h := hR2c false
      simpa [huna'] using h
    have hclose : ∀ (hst : c.incarnation.state = .SynSent ∨
        (c.incarnation.state = .SynReceived ∧
          ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) ∧ c.incarnation.opened = .Active)),
        ∃ c' : conn.Conn B E,
          output.Conn.retransmit_timeout bR bM eR eM c now = ok c' ∧
          c' = { R1x with
              incarnation.state := .Closed, owes := false, incarnation.ack_owed := false, changed := true,
              incarnation.keep_alive_owed := conn.KeepAlive.No,
              incarnation.cold_mask := R1x.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
              incarnation.timers := conn.Timers.NONE,
              incarnation.send := { c.send with fin := .None },
              incarnation.retrans.first_handoff := .None,
              send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
              recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
              early := { c.early with len := 0#usize, dropped := 0#u64 },
              incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
              incarnation.tw_at_far := false,
              reports := { synR1Reports c with close := conn.CloseReport.Aborted, pending := true },
              reopen := conn.ReopenState.NONE,
              sacked := { c.sacked with len := 0#usize, dropped := 0#u64 } } := by
      intro hst
      refine ⟨_, ?_, rfl⟩
      have hnot_tw : ((TcpEffect.retransIsSynReceived self1 && self1.reopen.from_tw) &&
          c.reopen.saved.isSome) = false := by
        unfold TcpEffect.retransIsSynReceived
        rcases hst with h | ⟨h, htw, -⟩
        · simp [self1, h]
        · simp only [self1, h, Bool.true_and, Bool.and_eq_false_iff]
          by_cases h1 : c.reopen.from_tw = true
          · right; cases h2 : c.reopen.saved.isSome
            · rfl
            · exact absurd ⟨h1, h2⟩ htw
          · left; simpa using h1
      have hnot_lis : (TcpEffect.retransIsSynReceived self1 &&
          (match self1.incarnation.opened with | .Active => false | .Passive => true)) = false := by
        unfold TcpEffect.retransIsSynReceived
        rcases hst with h | ⟨-, -, h⟩
        · simp [self1, h]
        · simp [self1, h]
      refine (TcpEffect.retransmit_timeout_effect bR bM eR eM c now _).mpr
        (.abort_close hcl (by rw [hsince]; exact hel) hr2exp
          (by rewrite [conn.ReopenState.has_saved_eq]; cases c.reopen.saved <;> rfl)
          hnot_tw hnot_lis
          (by rewrite [TcpEffect.ring_clear_eq]; rfl)
          (by rewrite [TcpEffect.ring_clear_eq]; rfl)
          (TcpEffect.runs_clear_eq eR eM self1.early)
          (TcpEffect.runs_clear_eq eR eM self1.sacked) ?_)
      rw [haged, hrep]
      dsimp only [R1x]
      rw [TcpEffect.close_row_eq]
      simp only [lift, bind_ok, hrst', uncurry_apply_pair, reopenState_NONE_lit]
      rfl
    rcases hsyn' with hss | hsr
    · obtain ⟨c', hrun, hc'⟩ := hclose (Or.inl hss)
      obtain ⟨hrs_ft, hrs_act⟩ := reopenState_none_full_spec
      refine ⟨c', hrun, fun _ => ⟨(fun hc => by have h := hss.symm.trans hc; cases h),
        (fun hc => by have h := hss.symm.trans hc; cases h), fun _ => ⟨_, hrs_ft, hrs_act, hc'⟩⟩,
        fun h => absurd hR2 h, fun h => absurd hR2 h⟩
    · by_cases htw : c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true
      · obtain ⟨saved, hsaved⟩ := Option.isSome_iff_exists.mp htw.2
        obtain ⟨mask, hrtw, -⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec bR bM eR eM R1x saved hsaved
        obtain ⟨b4, hb4, -⟩ := time_wait_due_spec bR bM eR eM
          { TcpLayerTopTimersTickRto.timeWaitRestoreRow R1x saved with
            incarnation.cold_mask := mask, changed := true } now
        obtain ⟨c', hpost⟩ : ∃ c' : conn.Conn B E,
            (do
              let b4 ← conn.Conn.time_wait_due bR bM eR eM
                { TcpLayerTopTimersTickRto.timeWaitRestoreRow R1x saved with
                  incarnation.cold_mask := mask, changed := true } now
              if b4 then
                arrive.Conn.close_row bR bM eR eM
                  { ({ TcpLayerTopTimersTickRto.timeWaitRestoreRow R1x saved with
                      incarnation.cold_mask := mask, changed := true } : conn.Conn B E) with
                    reports := { R1x.reports with close := conn.CloseReport.Normal, pending := true } }
              else ok { TcpLayerTopTimersTickRto.timeWaitRestoreRow R1x saved with
                  incarnation.cold_mask := mask, changed := true }) = ok c' := by
          rw [hb4, bind_ok]
          cases b4
          · exact ⟨_, rfl⟩
          · obtain ⟨_, row', -, hcl', -⟩ := close_row_spec bR bM eR eM
              { ({ TcpLayerTopTimersTickRto.timeWaitRestoreRow R1x saved with
                  incarnation.cold_mask := mask, changed := true } : conn.Conn B E) with
                reports := { R1x.reports with close := conn.CloseReport.Normal, pending := true } }
            exact ⟨row', hcl'⟩
        refine ⟨c', ?_, fun _ => ⟨(fun _ _ _ => ⟨_, hrtw, hpost⟩),
          (fun _ h _ => absurd htw h),
          fun h => h.elim (fun hc => by have h := hsr.symm.trans hc; cases h) (fun h1 => absurd htw h1.1)⟩,
          fun h => absurd hR2 h, fun h => absurd hR2 h⟩
        refine (TcpEffect.retransmit_timeout_effect bR bM eR eM c now c').mpr
          (.restore_time_wait hcl (by rw [hsince]; exact hel) hr2exp hsr htw.1
            (by rewrite [conn.ReopenState.has_saved_eq]; simp only [self1, hsaved]) ?_)
        rw [haged]
        let restored := { TcpLayerTopTimersTickRto.timeWaitRestoreRow R1x saved with
          incarnation.cold_mask := mask, changed := true }
        cases hb4' : b4
        · rw [hb4'] at hb4
          have hkept : arrive.Conn.restore_time_wait_at bR bM eR eM R1x now = ok restored :=
            (TcpEffect.restore_time_wait_at_effect bR bM eR eM R1x now restored).mpr (.keep hrtw hb4)
          simp only [hb4, bind_ok, Bool.false_eq_true, ↓reduceIte] at hpost
          rw [← ok_inj hpost]
          exact hkept
        · rw [hb4'] at hb4
          simp only [hb4, bind_ok, ↓reduceIte] at hpost
          exact (TcpEffect.restore_time_wait_at_effect bR bM eR eM R1x now c').mpr
            (.due hrtw hb4 hpost)
      · by_cases hop : c.incarnation.opened = .Passive
        · obtain ⟨_, row', -, hla, -⟩ := listen_again_spec bR bM eR eM R1x
          refine ⟨row', ?_, fun _ => ⟨(fun _ h1 h2 => absurd ⟨h1, h2⟩ htw), (fun _ _ _ => hla),
            fun h => h.elim (fun hc => by have h := hsr.symm.trans hc; cases h)
              (fun h1 => by have h2 : c.incarnation.opened = .Active := h1.2; rw [hop] at h2; cases h2)⟩,
            fun h => absurd hR2 h, fun h => absurd hR2 h⟩
          have hnot_tw : (self1.reopen.from_tw && c.reopen.saved.isSome) = false := by
            simp only [Bool.and_eq_false_iff, self1]
            by_cases h1 : c.reopen.from_tw = true
            · right; cases h2 : c.reopen.saved.isSome
              · rfl
              · exact absurd ⟨h1, h2⟩ htw
            · left; simpa using h1
          refine (TcpEffect.retransmit_timeout_effect bR bM eR eM c now row').mpr
            (.listen_again hcl (by rw [hsince]; exact hel) hr2exp
              (by rewrite [conn.ReopenState.has_saved_eq]; cases c.reopen.saved <;> rfl)
              hnot_tw hsr hop (by rw [haged]; exact hla))
        · have hop_act : c.incarnation.opened = .Active := by
            cases h : c.incarnation.opened
            · rfl
            · exact absurd h hop
          obtain ⟨c', hrun, hc'⟩ := hclose (Or.inr ⟨hsr, htw, hop_act⟩)
          obtain ⟨hrs_ft, hrs_act⟩ := reopenState_none_full_spec
          refine ⟨c', hrun, fun _ => ⟨(fun _ h1 h2 => absurd ⟨h1, h2⟩ htw),
            (fun _ _ hc => absurd hc hop),
            fun _ => ⟨_, hrs_ft, hrs_act, hc'⟩⟩, fun h => absurd hR2 h, fun h => absurd hR2 h⟩
  · -- No R2: the timer backs off.
    have hR2c : ∀ pab : Bool,
        ((((decide (c.incarnation.retrans.retry_since < seq.FAR) &&
          decide (synCount c > conn.R1_RETRANSMISSIONS)) &&
          decide (c.incarnation.retrans.r2_syn_ms < seq.FAR)) &&
          decide (el ≥ c.incarnation.retrans.r2_syn_ms)) &&
          decide (¬ ((decide (¬ (c.incarnation.send.una = c.incarnation.send.iss)) &&
            decide (c.incarnation.send.window = 0#u64)) && pab) = true)) = false := by
      intro pab
      rw [Bool.eq_false_iff]
      intro h
      apply hR2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, ?_⟩
      have h2 := h.1.2
      change c.incarnation.retrans.r2_syn_ms.val ≤ el.val at h2
      rw [helv] at h2; exact h2
    have hr2exp : TcpEffect.retransR2Expired self1 el = false := by
      unfold TcpEffect.retransR2Expired
      rw [hzw, hsince, hcnt, hr2ms]
      simp only [Bool.false_and, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true]
      have h := hR2c false
      simpa [huna'] using h
    obtain ⟨rtt1, hrtt1, hrtt1_eq⟩ :=
      ok_of_spec (RttProofs.tcp_expire_spec c.incarnation.rtt_config c.incarnation.rtt true hvalid hbnd)
    have hrtt1_bnd : (RttProofs.tcp rtt1).Bounded := by
      rw [hrtt1_eq]; exact RttSpec.FiniteTcp.expire_bounded ⟨RttProofs.config c.rtt_config, hvalid⟩ _ true hbnd
    by_cases hfl : c.incarnation.send.max = c.incarnation.send.una
    · -- No flight: mark the pending SYN and back off the estimator and timer.
      obtain ⟨rto, hrto, hrto_v⟩ := TcpEffect.rto_ms_exists bR bM eR eM
        ({ R1x with
          incarnation.rtt := rtt1,
          incarnation.congestion.recover := c.incarnation.send.iss,
          incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil c.send true } : conn.Conn B E)
      let armed : conn.Conn B E := { R1x with
        incarnation.rtt := rtt1,
        incarnation.congestion.recover := c.incarnation.send.iss,
        incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil c.send true,
        incarnation.timers := { c.timers with retransmit := core.num.U64.saturating_add now rto },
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
      refine ⟨finish, ?_, fun h => absurd h hR2, fun _ _ => ?_,
        fun _ hne => absurd hfl hne⟩
      · have hred : TcpEffect.backoffReducedUntil R1x true =
            TcpLayerTier1.waitingFirstReducedUntil c.send true := by
          by_cases h : c.incarnation.send.max = c.incarnation.send.iss <;>
            simp [TcpEffect.backoffReducedUntil, TcpLayerTier1.waitingFirstReducedUntil, R1x, h]
        have hpre : TcpEffect.backoffPreRto R1x true rtt1 =
            { R1x with
              incarnation.rtt := rtt1,
              incarnation.congestion.recover := c.incarnation.send.iss,
              incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil c.send true } := by
          simp only [TcpEffect.backoffPreRto, hred]
          dsimp only [R1x]
          rw [huna']
        have harm_eq : TcpEffect.backoffArmed R1x now true rtt1 rto = armed := by
          simp only [TcpEffect.backoffArmed, hred, armed]
          dsimp only [R1x]
          rw [huna']
        have hbwf_run : TcpEffect.BackoffWaitingFirstRun bR bM eR eM R1x now true finish := by
          cases hidle : idleOn
          · have hfin : finish = armed := by simp [finish, hidle]
            rw [hfin, ← harm_eq]
            exact .idle_off (by simpa [R1x] using hrtt1)
              (by rw [hpre]; exact hrto)
              (by rw [harm_eq, ← hidle]; exact hIdleOn)
          · have hfin : finish = { armed with
                incarnation.timers := { armed.timers with idle := idleAt, wake := wakeAt },
                incarnation.keep_alive_at := TcpLayerTopCloseArriveSpec.keepAliveVal armed,
                incarnation.user_timeout_at := TcpLayerTopCloseArriveSpec.userTimeoutVal armed } := by
              simp [finish, hidle]
            have hka_far : finish.incarnation.keep_alive_at = seq.FAR := by
              rw [hfin]
              unfold TcpLayerTopCloseArriveSpec.keepAliveVal
              rcases hsyn with h | h <;> simp [armed, R1x, h]
            have hka_not_due : seq.reached finish.incarnation.keep_alive_at now = ok false := by
              rw [hka_far]
              exact TcpLayerTier1.reached_far now
            exact .idle_quiet (by simpa [R1x] using hrtt1)
              (by rw [hpre]; exact hrto)
              (by rw [harm_eq, ← hidle]; exact hIdleOn)
              (by rw [harm_eq, hfin]; exact hArm)
              hka_not_due
        have hbwf := (TcpEffect.backoff_waiting_first_effect bR bM eR eM R1x now true finish).mpr hbwf_run
        refine (TcpEffect.retransmit_timeout_effect bR bM eR eM c now finish).mpr
          (.backoff_waiting_first hcl (by rw [hsince]; exact hel) hr2exp hfl ?_)
        rw [haged]
        dsimp only [self1]
        rw [huna', decide_eq_true rfl]
        exact hbwf
      · refine ⟨rtt1, rto, hrtt1_eq, hrtt1_bnd, hrto_v, ?_⟩
        cases idleOn
        · exact ⟨_, _, _, _, id, rfl⟩
        · exact ⟨_, _, _, _, fun _ => hIdleAt, rfl⟩
    · -- The SYN is in flight: the full timeout.
      let cwr1 : Bool := if ecnOn c.incarnation.agreed.ecn then true else c.incarnation.ecn.cwr_owed
      let red1 : U64 := c.incarnation.send.max
      have hsc_ex : ∃ (i1 i2 : U64), TcpEffect.RetransLossSpan self1 (i1, i2) := by
        cases hrec : c.incarnation.congestion.recovery with
        | Fast =>
          obtain ⟨span, hspan, -⟩ := TcpEffect.max64_exists c.incarnation.send_cold.loss_flight 1#u64
          exact ⟨_, _, .fast hrec hspan⟩
        | None | Timeout =>
          exact ⟨_, _, .other (by simp [self1, hrec])⟩
      obtain ⟨sc1, sc2, hspan_run⟩ := hsc_ex
      obtain ⟨fl, hfl_eq, -⟩ := sub0_spec c.incarnation.send.max c.incarnation.send.una
      have hflight : congestion.flight self1.incarnation.send.una self1.incarnation.send.max = ok fl := by
        rw [TcpEffect.Congestion.flight_eq]; exact hfl_eq
      have hcg_ex : ∃ (cg1 : congestion.Congestion) (cb1 : congestion.Cubic),
          (∀ beyondProbe : Bool, TcpEffect.RetransTimeoutCongestion self1 beyondProbe
            (cg1, cwr1, { c.incarnation.cc with cubic := cb1 })) ∧
          cg1.mss = c.congestion.mss ∧ cg1.cwnd = c.congestion.mss ∧
          cg1.recovery = congestion.Recovery.Timeout ∧ cg1.recover.val = c.incarnation.send.max.val - 1 := by
        have hcwr_eq : TcpEffect.retransCwrOwed self1 = cwr1 := by
          unfold TcpEffect.retransCwrOwed
          cases h : c.incarnation.agreed.ecn <;> simp [cwr1, ecnOn, self1, h]
        cases halg : c.settings.algorithm with
        | Reno =>
          obtain ⟨cg1, hcg1, hcwnd1, hmss1, -, hrec1, hrcv1, -⟩ :=
            TcpLayerTopTimersTickRto.congestion_timeout_spec c.incarnation.congestion fl c.incarnation.send.max
              (c.incarnation.send.iss < c.incarnation.send_cold.timer_resent_end) hcg.1
          refine ⟨cg1, c.incarnation.cc.cubic, fun beyondProbe => ?_, hmss1, hcwnd1, hrec1, hrcv1⟩
          have hrun := TcpEffect.RetransTimeoutCongestion.reno (self1 := self1) (beyondProbe := beyondProbe)
            (by simp [hzw]) halg hflight (by simpa [self1, huna'] using hcg1)
          simpa [hzw, hcwr_eq] using hrun
        | Cubic =>
          obtain ⟨cg1, cb1, hcg1, hcwnd1, hmss1, -, hrec1, hrcv1, -⟩ :=
            TcpLayerTopTimersTickRto.congestion_cubic_timeout_spec c.incarnation.congestion
              c.incarnation.cc.cubic fl c.incarnation.send.max
              (c.incarnation.send.iss < c.incarnation.send_cold.timer_resent_end) hcg.1
          refine ⟨cg1, cb1, fun beyondProbe => ?_, hmss1, hcwnd1, hrec1, hrcv1⟩
          have hrun := TcpEffect.RetransTimeoutCongestion.cubic (self1 := self1) (beyondProbe := beyondProbe)
            (by simp [hzw]) halg hflight (by simpa [self1, huna'] using hcg1)
          simpa [hzw, hcwr_eq] using hrun
      obtain ⟨cg1, cb1, hcg_run, hmss1, hcwnd1, hrec1, hrcv1⟩ := hcg_ex
      have hwf1 : seq.CYCLE.val < c.send.max.val → c.send.max.val < seq.LIMIT.val →
          CongestionWf cg1 cb1 := by
        intro hlo hhi
        have hm : cg1.mss.val ≤ 65535 := by rw [hmss1]; exact hcg.1
        have hlo' : seq.CYCLE.val < c.incarnation.send.max.val := hlo
        have hhi' : c.incarnation.send.max.val < seq.LIMIT.val := hhi
        exact ⟨hm, by omega, by omega⟩
      let pre1 : conn.Conn B E :=
        { R1x with
          incarnation.congestion := cg1,
          incarnation.karn := { c.incarnation.karn with active := false },
          incarnation.ecn := { c.incarnation.ecn with cwr_owed := cwr1, reduced_until := red1, timer_hold := false },
          incarnation.send_cold := { c.incarnation.send_cold with
            limited_sent := ls0, limited_credit := lc0,
            prev_loss_start := sc1, prev_loss_end := sc2,
            sack_resent := 0#u64, ep_seg_budget := 0#u64, ep_seg_sent := 0#u64 },
          incarnation.cc := { c.incarnation.cc with cubic := cb1 },
          sacked := { c.sacked with len := 0#usize, dropped := 0#u64 } }
      obtain ⟨m1, hm1, hm1_def⟩ := refresh_cold_mask_spec bR bM eR eM pre1
      have hcms1 := refresh_cold_mask_sound bR bM eR eM pre1 m1 hm1
      let preU : conn.Conn B E :=
        { pre1 with
          incarnation.cold_mask := m1,
          incarnation.send := { c.incarnation.send with next := c.incarnation.send.iss },
          incarnation.rtt := rtt1 }
      let pre2 : conn.Conn B E :=
        { preU with
          incarnation.resend := conn.Resend.No,
          incarnation.timers := { c.incarnation.timers with persist := seq.FAR } }
      obtain ⟨u, hu⟩ := unsent_exists bR bM eR eM preU
      obtain ⟨rto1, hrto1, hrto1_v⟩ := TcpEffect.rto_ms_exists bR bM eR eM pre2
      let c_out : conn.Conn B E :=
        { pre2 with
          incarnation.timers := { c.incarnation.timers with
            retransmit := core.num.U64.saturating_add now rto1, persist := seq.FAR } }
      have hrun : output.Conn.retransmit_timeout bR bM eR eM c now = ok c_out := by
        have hpre1 : TcpEffect.retransPreRefresh self1
            { c.sacked with len := 0#usize, dropped := 0#u64 } sc1 sc2 cg1 cwr1
            { c.incarnation.cc with cubic := cb1 } = pre1 := by
          simp only [TcpEffect.retransPreRefresh, hcm, hcnt, hr1a, hna, hrep, self1, pre1, R1x, red1]
        have hnext : TcpEffect.retransNextSeq self1 { pre1 with incarnation.cold_mask := m1 } =
            c.incarnation.send.iss := by
          unfold TcpEffect.retransNextSeq
          simp [self1, pre1, R1x, huna']
        have hres : TcpEffect.retransResend self1 u = conn.Resend.No := by
          unfold TcpEffect.retransResend
          simp [hzw]
        have hpreU : TcpEffect.retransPreUnsent { pre1 with incarnation.cold_mask := m1 }
            (TcpEffect.retransNextSeq self1 { pre1 with incarnation.cold_mask := m1 }) rtt1 = preU := by
          simp only [TcpEffect.retransPreUnsent, hnext, preU, pre1, R1x]
        have hpre2 : TcpEffect.retransPreRto { pre1 with incarnation.cold_mask := m1 }
            (TcpEffect.retransResend self1 u)
            (TcpEffect.retransNextSeq self1 { pre1 with incarnation.cold_mask := m1 }) rtt1 = pre2 := by
          simp only [TcpEffect.retransPreRto, hres, hnext, pre2, preU, pre1, R1x]
        have hout_eq : TcpEffect.retransArmed { pre1 with incarnation.cold_mask := m1 } now
            (TcpEffect.retransResend self1 u)
            (TcpEffect.retransNextSeq self1 { pre1 with incarnation.cold_mask := m1 }) rtt1 rto1 = c_out := by
          simp only [TcpEffect.retransArmed, hres, hnext, c_out, pre2, preU, pre1, R1x]
        rw [← hout_eq]
        refine (TcpEffect.retransmit_timeout_effect bR bM eR eM c now _).mpr
          (.retransmit hcl (by rw [hsince]; exact hel) hr2exp hfl
            (TcpEffect.runs_clear_eq eR eM self1.sacked)
            hspan_run
            (TcpLayerTier1.flight_beyond_probe_ok _)
            (hcg_run _)
            (by rw [hpre1]; exact hm1)
            (by dsimp only [self1, pre1, R1x]; rw [huna', decide_eq_true rfl]; exact hrtt1)
            (by rw [hpreU]; exact hu)
            (by rw [hpre2]; exact hrto1))
      refine ⟨c_out, hrun, fun h => absurd h hR2, fun _ h => absurd h hfl, fun _ _ => ?_⟩
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm1_def.trans hcm1_def, hcms1,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, by dsimp only [c_out]; rw [sat_add_val, hrto1_v]; rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, hwf1, hmss1, hcwnd1, hrec1, hrtt1_bnd, hrtt1_eq, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        (fun hon => by simp [c_out, pre2, preU, pre1, cwr1, red1, ecnOn, hon]),
        (fun hoff => by simp [c_out, pre2, preU, pre1, cwr1, red1, ecnOn, hoff]),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
  have hlc : (limitedCleared d).incarnation.cold_mask = (limitedCleared c).incarnation.cold_mask := by
    by_cases h : ((c.incarnation.cold_mask &&& conn.COLD_LIMITED) != 0#u8) = true
    · simp only [limitedCleared, hcm, h, ↓reduceIte]
    · simp only [limitedCleared, hcm, h, ↓reduceIte, Bool.false_eq_true]
  refine ⟨?_, ?_, hreps, hfire, hon, hcount⟩
  · simp only [synR1Row, hnew, hlc]
  · simp only [synR1Row, hrt, hcount, hfire]

end TcpLayerTopHandshakeTickSpecs
