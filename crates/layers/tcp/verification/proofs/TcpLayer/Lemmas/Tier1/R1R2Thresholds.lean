import FictionetLayerTcp
import Library
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Timers.Retransmit.RtoReads
import TcpLayer.Lemmas.Timers.Retransmit.RtoOutcomes
import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

/-! # The R1 and R2 thresholds of the retransmission timeout

`r1_r2_thresholds_rfc` reads `Conn::retransmit_timeout` through its effect
(`RetransmitTimeoutRun`): at R2 a SYN-RECEIVED row that `returns_to_listen`
goes back to LISTEN, and any other row is closed `Aborted` with its buffers empty; an
answered zero-window probe keeps the state; at R1 the row owes negative
advice and reports R1 once.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTier1

open TcpLayerRetransmitTimeout TcpLayerTopTimersTickRto

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- R1 reached marks the row: advised, negative advice owed, and R1 reported
the first time with reports on. -/
private theorem advised_r1 (c : conn.Conn B E)
    (reached : r1Reached (clearLimitedTransmit c) = true) :
    (advised (clearLimitedTransmit c)).incarnation.retrans.r1_advised = true ∧
    (advised (clearLimitedTransmit c)).incarnation.retrans.negative_advice_owed = true ∧
    (c.incarnation.retrans.r1_advised = false → c.settings.reports = .On →
      (advised (clearLimitedTransmit c)).reports.r1 = true ∧
        (advised (clearLimitedTransmit c)).reports.pending = true) := by
  refine ⟨?_, ?_, fun first enabled => ?_⟩
  · show r1Advised (clearLimitedTransmit c) = true
    unfold r1Advised
    rw [reached]
    rfl
  · show adviceOwed (clearLimitedTransmit c) = true
    unfold adviceOwed
    rw [reached]
    rfl
  · show (r1Reports (clearLimitedTransmit c)).r1 = true ∧
      (r1Reports (clearLimitedTransmit c)).pending = true
    have firstHit : (firstR1 (clearLimitedTransmit c) && reportsOn (clearLimitedTransmit c)) = true := by
      unfold firstR1 reportsOn
      rw [reached]
      change (true && !c.incarnation.retrans.r1_advised &&
        (match c.settings.reports with | .Off => false | .On => true)) = true
      rw [first, enabled]
      rfl
    unfold r1Reports
    rw [ite_eq_left firstHit]
    exact ⟨rfl, rfl⟩

/-- RFC 9293 §3.8.3 (MUST-20..23, `R1Ok`, `R2Ok`, `TimeoutCloseOk`), §3.6
(MUST-12), §3.9.1.8 (MUST-47), and §3.8.6.1 (MUST-37): on retransmission timer
expiry (`output.Conn.retransmit_timeout`):
- When the due timeout passes the R1 count and the elapsed R2 limit (using
  `r2_syn_ms` while the local SYN is unacknowledged) in an unanswered stall:
  a SYN-RECEIVED row that `returns_to_listen` (opened passively, the user has
  not called CLOSE) goes back to LISTEN; any other row closes (`Closed`),
  queues `CloseReport.Aborted` with `reports.pending = true`, flushes the
  send, early, and SACK buffers, and keeps the octets received in order.
- Text or a FIN sent again into a closed window and answered (`send.window = 0 ∧
  probe_answered = .Yes ∧ send.max ≠ send.una ∧ ¬syn`) keeps the connection open (MUST-37).
- When the timeout count reaches R1 in an unanswered stall, the handler sets
  `r1_advised` and `negative_advice_owed`, and the first time, with reports
  on, `reports.r1` and `reports.pending`.
- Default SYN R2 is at least 3 minutes (180,000 ms, MUST-23), R1 is at least 3
  due retransmission timeouts (SHLD-10), and R2 additionally requires its
  elapsed limit. -/
theorem r1_r2_thresholds_rfc
    (c c' : conn.Conn B E) (now : U64)
    (h : output.Conn.retransmit_timeout iR iM eR eM c now = ok c') :
    let syn : Bool := decide (c.incarnation.send.una = c.incarnation.send.iss)
    let since : U64 :=
      if !syn && c.incarnation.send.window == 0#u64 then c.incarnation.retrans.probe_since else c.incarnation.retrans.retry_since
    let r2 : U64 := if syn then c.incarnation.retrans.r2_syn_ms else c.settings.r2_ms
    let elapsed : Nat := now.val - since.val
    let counted := core.num.U8.saturating_add c.incarnation.retrans.retransmissions 1#u8
    let zwpAnswered : Prop :=
      c.incarnation.send.window = 0#u64 ∧
        (c.incarnation.probe_answered = .Yes ∧ c.incarnation.send.max ≠ c.incarnation.send.una) ∧ syn = false
    ((since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < counted.val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ elapsed ∧ ¬ zwpAnswered) →
      (c.incarnation.state = .SynReceived ∧
        (c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None) →
        c'.incarnation.state = .Listen) ∧
      (¬ (c.incarnation.state = .SynReceived ∧
          (c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None)) →
        c'.incarnation.state = .Closed ∧
        c'.reports.close = .Aborted ∧
        c'.reports.pending = true ∧
        c'.send_buffer.len = 0#usize ∧
        c'.recv_buffer = c.recv_buffer ∧
        c'.early.len = 0#usize ∧
        c'.sacked.len = 0#usize)) ∧
    (zwpAnswered → c'.incarnation.state = c.incarnation.state) ∧
    ((since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ counted.val ∧
        ¬ zwpAnswered) →
      c'.incarnation.retrans.r1_advised = true ∧
      c'.incarnation.retrans.negative_advice_owed = true ∧
      (c.incarnation.retrans.r1_advised = false → c.settings.reports = .On →
        c'.reports.r1 = true ∧ c'.reports.pending = true)) ∧
    (180000 ≤ conn.RetransLimits.DEFAULT.r2_syn_ms.val ∧
      3 ≤ conn.R1_RETRANSMISSIONS.val ∧
      TcpProtoSpec.Threshold.lt
        (TcpProtoSpec.Threshold.timeouts conn.R1_RETRANSMISSIONS.val)
        (TcpProtoSpec.Threshold.elapsed conn.RetransLimits.DEFAULT.r2_syn_ms.val)) := by
  intro syn since r2 elapsed counted zwpAnswered
  have hdef := retrans_limits_default_rfc
  have defaults := And.intro hdef.1 (And.intro hdef.2.1 hdef.2.2.2)
  -- The answered probe, as the tick proofs state it.
  have answered : zwpAnswered ↔ (c.incarnation.send.una ≠ c.incarnation.send.iss ∧
      c.incarnation.send.window = 0#u64 ∧ TcpEffect.resendAnswered c = true) := by
    show (_ ∧ _ ∧ decide _ = false) ↔ _
    rw [decide_eq_false_iff_not, TcpEffect.resendAnswered_iff]
    exact ⟨fun ⟨w, p, s⟩ => ⟨s, w, p⟩, fun ⟨s, w, p⟩ => ⟨w, p, s⟩⟩
  -- An eligible timeout counts one more retransmission.
  have countEq (finite : since.val < seq.FAR.val) (unanswered : ¬ zwpAnswered) :
      rtoExpiryCount c = counted :=
    rtoExpiryCount_of_eligible c finite (fun z => unanswered (answered.mpr z))
  have r1Of (cond : since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ counted.val ∧
      ¬ zwpAnswered) : r1Reached (clearLimitedTransmit (retransmitCancelled c)) = true :=
    (r1Reached_clear c).mpr ⟨cond.1, by rw [countEq cond.1 cond.2.2]; exact cond.2.1,
      fun z => cond.2.2 (answered.mpr z)⟩
  have r2Of (el : U64) (elv : el.val = now.val - (TcpLayerRetransmitTimeout.since (clearLimitedTransmit (retransmitCancelled c))).val)
      (cond : since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < counted.val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ elapsed ∧ ¬ zwpAnswered) :
      r2Due (clearLimitedTransmit (retransmitCancelled c)) el = true :=
    (r2Due_clear c now el elv).mpr ⟨cond.1, by rw [countEq cond.1 cond.2.2.2.2]; exact cond.2.1,
      cond.2.2.1, cond.2.2.2.1, fun z => cond.2.2.2.2 (answered.mpr z)⟩
  -- An answered probe is not R2.
  have notR2Of (el : U64) (elv : el.val = now.val - (TcpLayerRetransmitTimeout.since (clearLimitedTransmit (retransmitCancelled c))).val)
      (z : zwpAnswered) : r2Due (clearLimitedTransmit (retransmitCancelled c)) el = false := by
    cases due : r2Due (clearLimitedTransmit (retransmitCancelled c)) el
    · rfl
    · exact (((r2Due_clear c now el elv).mp due).2.2.2.2 (answered.mp z)).elim
  have elapsedOf {el : U64} (run : seq.sub0 now (TcpLayerRetransmitTimeout.since (clearLimitedTransmit (retransmitCancelled c))) = ok el) :
      el.val = now.val - (TcpLayerRetransmitTimeout.since (clearLimitedTransmit (retransmitCancelled c))).val := by
    obtain ⟨r, hr, hrv⟩ := sub0_eq now (TcpLayerRetransmitTimeout.since (clearLimitedTransmit (retransmitCancelled c)))
    rw [hr] at run
    rw [← Library.ok_inj run, hrv]
  have backSame : TcpLayerReturnsToListen.returnsToListen (advised (clearLimitedTransmit (retransmitCancelled c))) =
      TcpLayerReturnsToListen.returnsToListen c := rfl
  have run := (retransmit_timeout_effect iR iM eR eM c now c').mp h
  cases run with
  | listen clear elapsedRun r2Run synRcvd back listen =>
    obtain rfl := Library.ok_inj (clear.symm.trans (conn.Conn.clear_limited_transmit_eq iR iM eR eM (retransmitCancelled c)))
    obtain ⟨listened⟩ :=
      (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM _ _).mp listen
    rw [TcpEffect.listen_again_eq] at listened
    obtain rfl := (Library.ok_inj listened).symm
    rw [TcpLayerPassiveBackToListen.abandon_eq_with_reports]
    have backs : TcpLayerReturnsToListen.returnsToListen c = true := by
      rw [← backSame]
      exact Library.ok_inj ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM _).symm.trans back)
    refine ⟨fun _ => ⟨fun _ => rfl,
        fun notListening => absurd ⟨synRcvd, (TcpLayerReturnsToListen.returnsToListen_iff c).mp backs⟩
          notListening⟩,
      fun z => absurd r2Run (by rw [notR2Of _ (elapsedOf elapsedRun) z]; exact Bool.false_ne_true),
      fun cond => ?_, defaults⟩
    · obtain ⟨a1, a2, a3⟩ := advised_r1 c (r1Of cond)
      exact ⟨a1, a2, fun f o =>
        ⟨(TcpLayerPassiveBackToListen.abandonedReports_kept _ _).2.2.2.2.trans (a3 f o).1,
          TcpLayerPassiveBackToListen.abandonedReports_pending_kept (a3 f o).2⟩⟩
  | close clear elapsedRun r2Run stays notBack sendClear
      earlyClear sackedClear closeRow =>
    obtain rfl := Library.ok_inj (clear.symm.trans (conn.Conn.clear_limited_transmit_eq iR iM eR eM (retransmitCancelled c)))
    have backEq := Library.ok_inj ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM _).symm.trans stays)
    have marks := TcpLayerRtoOutcomes.aborted_marks iR iM eR eM (advised (clearLimitedTransmit (retransmitCancelled c))) c'
      sendClear earlyClear sackedClear closeRow
    refine ⟨fun _ => ⟨fun listening => ?_,
        fun _ => ⟨marks.closed, marks.aborted, marks.pending, marks.send_empty, marks.recv_kept,
          marks.early_empty, marks.sacked_empty⟩⟩,
      fun z => absurd r2Run (by rw [notR2Of _ (elapsedOf elapsedRun) z]; exact Bool.false_ne_true),
      fun cond => ?_, defaults⟩
    · exfalso
      have : (TcpLayerStateRead.synReceived c.incarnation.state &&
          TcpLayerReturnsToListen.returnsToListen (advised (clearLimitedTransmit (retransmitCancelled c)))) = true := by
        rw [listening.1, backSame, (TcpLayerReturnsToListen.returnsToListen_iff c).mpr listening.2]; rfl
      rw [backEq] at this
      exact absurd (notBack.symm.trans this) Bool.false_ne_true
    · obtain ⟨a1, a2, a3⟩ := advised_r1 c (r1Of cond)
      exact ⟨marks.r1_advised.trans a1, marks.advice_owed.trans a2, fun f o =>
        ⟨marks.r1_report.trans (a3 f o).1, marks.pending⟩⟩
  | waitingFirst clear elapsedRun notR2 _ backoff =>
    obtain rfl := Library.ok_inj (clear.symm.trans (conn.Conn.clear_limited_transmit_eq iR iM eR eM (retransmitCancelled c)))
    obtain ⟨state, -, -, -, -, -, -, -, -, -, retrans, reportsSame⟩ :=
      TcpLayerRtoOutcomes.backoff_frame iR iM eR eM (advised (clearLimitedTransmit (retransmitCancelled c))) c' now _ backoff
    refine ⟨fun cond => absurd notR2 (by rw [r2Of _ (elapsedOf elapsedRun) cond]; exact fun e => Bool.noConfusion e),
      fun _ => state, fun cond => ?_, defaults⟩
    obtain ⟨a1, a2, a3⟩ := advised_r1 c (r1Of cond)
    refine ⟨by rw [retrans]; exact a1, by rw [retrans]; exact a2, fun f o => ?_⟩
    rw [reportsSame]
    exact a3 f o
  | retransmit clear elapsedRun notR2 _ _ _ _ refresh _ _ _ rearm =>
    obtain rfl := Library.ok_inj (clear.symm.trans (conn.Conn.clear_limited_transmit_eq iR iM eR eM (retransmitCancelled c)))
    obtain ⟨mask, maskRun⟩ := refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans maskRun)
    cases rearm with
    | keep _ =>
      refine ⟨fun cond => absurd notR2 (by rw [r2Of _ (elapsedOf elapsedRun) cond]; exact fun e => Bool.noConfusion e),
        fun _ => rfl, fun cond => ?_, defaults⟩
      exact advised_r1 c (r1Of cond)
    | arm _ arm =>
      rw [TcpEffect.arm_idle_eq] at arm
      obtain rfl := Library.ok_inj arm
      refine ⟨fun cond => absurd notR2 (by rw [r2Of _ (elapsedOf elapsedRun) cond]; exact fun e => Bool.noConfusion e),
        fun _ => rfl, fun cond => ?_, defaults⟩
      exact advised_r1 c (r1Of cond)

end TcpLayerTier1
