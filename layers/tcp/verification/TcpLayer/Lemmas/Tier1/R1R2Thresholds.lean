import FictionetLayerTcp
import Library
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Timers.Retransmit.RtoReads
import TcpLayer.Lemmas.Timers.Retransmit.RtoOutcomes
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

/-! # The R1 and R2 thresholds of the retransmission timeout

`r1_r2_thresholds_rfc` reads `Conn::retransmit_timeout` through its effect
(`RetransmitTimeoutRun`): at R2 a SYN-RECEIVED row reopened from TIME-WAIT
goes back to it, a SYN-RECEIVED row that `returns_to_listen` goes back to
LISTEN, and any other row is closed `Aborted` with its buffers empty; an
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
  a SYN-RECEIVED row reopened from TIME-WAIT with the old incarnation saved
  goes back to TIME-WAIT (or closes normally when TIME-WAIT has run out); a
  SYN-RECEIVED row that `returns_to_listen` (opened passively, the user has
  not called CLOSE) goes back to LISTEN; any other row closes (`Closed`),
  queues `CloseReport.Aborted` with `reports.pending = true`, and flushes the
  send, receive, early, and SACK buffers.
- An answered zero-window probe (`send.window = 0 ∧ probe_answered = .Yes ∧
  ¬syn`) keeps the connection open (MUST-37).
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
      c.incarnation.send.window = 0#u64 ∧ c.incarnation.probe_answered = .Yes ∧ syn = false
    ((since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < counted.val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ elapsed ∧ ¬ zwpAnswered) →
      (c.incarnation.state = .SynReceived ∧ c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true →
        c'.incarnation.state = .TimeWait ∨
          (c'.incarnation.state = .Closed ∧ c'.reports.close = .Normal ∧ c'.reports.pending = true)) ∧
      (c.incarnation.state = .SynReceived ∧ ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) ∧
        (c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None) →
        c'.incarnation.state = .Listen) ∧
      (¬ (c.incarnation.state = .SynReceived ∧
          ((c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) ∨
            (c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None))) →
        c'.incarnation.state = .Closed ∧
        c'.reports.close = .Aborted ∧
        c'.reports.pending = true ∧
        c'.send_buffer.len = 0#usize ∧
        c'.recv_buffer.len = 0#usize ∧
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
      c.incarnation.send.window = 0#u64 ∧ c.incarnation.probe_answered = conn.Answered.Yes) := by
    show (_ ∧ _ ∧ decide _ = false) ↔ _
    rw [decide_eq_false_iff_not]
    exact ⟨fun ⟨w, p, s⟩ => ⟨s, w, p⟩, fun ⟨s, w, p⟩ => ⟨w, p, s⟩⟩
  -- An eligible timeout counts one more retransmission.
  have countEq (finite : since.val < seq.FAR.val) (unanswered : ¬ zwpAnswered) :
      rtoExpiryCount c = counted :=
    rtoExpiryCount_of_eligible c finite (fun z => unanswered (answered.mpr z))
  have r1Of (cond : since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ counted.val ∧
      ¬ zwpAnswered) : r1Reached (clearLimitedTransmit c) = true :=
    (r1Reached_clear c).mpr ⟨cond.1, by rw [countEq cond.1 cond.2.2]; exact cond.2.1,
      fun z => cond.2.2 (answered.mpr z)⟩
  have r2Of (el : U64) (elv : el.val = now.val - (TcpLayerRetransmitTimeout.since (clearLimitedTransmit c)).val)
      (cond : since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < counted.val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ elapsed ∧ ¬ zwpAnswered) :
      r2Due (clearLimitedTransmit c) el = true :=
    (r2Due_clear c now el elv).mpr ⟨cond.1, by rw [countEq cond.1 cond.2.2.2.2]; exact cond.2.1,
      cond.2.2.1, cond.2.2.2.1, fun z => cond.2.2.2.2 (answered.mpr z)⟩
  -- An answered probe is not R2.
  have notR2Of (el : U64) (elv : el.val = now.val - (TcpLayerRetransmitTimeout.since (clearLimitedTransmit c)).val)
      (z : zwpAnswered) : r2Due (clearLimitedTransmit c) el = false := by
    cases due : r2Due (clearLimitedTransmit c) el
    · rfl
    · exact (((r2Due_clear c now el elv).mp due).2.2.2.2 (answered.mp z)).elim
  have elapsedOf {el : U64} (run : seq.sub0 now (TcpLayerRetransmitTimeout.since (clearLimitedTransmit c)) = ok el) :
      el.val = now.val - (TcpLayerRetransmitTimeout.since (clearLimitedTransmit c)).val := by
    obtain ⟨r, hr, hrv⟩ := sub0_eq now (TcpLayerRetransmitTimeout.since (clearLimitedTransmit c))
    rw [hr] at run
    rw [← Library.ok_inj run, hrv]
  have backSame : TcpLayerReturnsToListen.returnsToListen (advised (clearLimitedTransmit c)) =
      TcpLayerReturnsToListen.returnsToListen c := rfl
  have run := (retransmit_timeout_effect iR iM eR eM c now c').mp h
  cases run with
  | timeWait clear elapsedRun r2Run synRcvd fromTw hasSaved restore =>
    obtain rfl := Library.ok_inj (clear.symm.trans (clearLimitedTransmit_run iR iM eR eM c))
    have saved : c.reopen.saved.isSome = true := by
      have := hasSaved.symm.trans (reopen_has_saved_eq _)
      exact (Library.ok_inj this).symm
    have marks := TcpLayerRtoOutcomes.restore_at_marks iR iM eR eM
      (advised (clearLimitedTransmit c)) c' now saved restore
    refine ⟨fun _ => ⟨fun _ => marks.ends, fun h2 => absurd ⟨fromTw, saved⟩ h2.2.1,
        fun h3 => absurd ⟨synRcvd, Or.inl ⟨fromTw, saved⟩⟩ h3⟩,
      fun z => absurd r2Run (by rw [notR2Of _ (elapsedOf elapsedRun) z]; exact Bool.false_ne_true),
      fun cond => ?_, defaults⟩
    obtain ⟨a1, a2, a3⟩ := advised_r1 c (r1Of cond)
    exact ⟨marks.r1_advised.trans a1, marks.advice_owed.trans a2, fun f o =>
      ⟨marks.r1_report.trans (a3 f o).1, marks.pending_kept (a3 f o).2⟩⟩
  | listen clear elapsedRun r2Run synRcvd hasSaved notRestored back listen =>
    obtain rfl := Library.ok_inj (clear.symm.trans (clearLimitedTransmit_run iR iM eR eM c))
    have savedEq := Library.ok_inj (hasSaved.symm.trans (reopen_has_saved_eq _))
    subst savedEq
    obtain ⟨_, listened, -, run, shape, -⟩ :=
      passive_back_to_listen_spec iR iM eR eM (advised (clearLimitedTransmit c))
    obtain rfl := Library.ok_inj (listen.symm.trans run)
    subst shape
    have backs : TcpLayerReturnsToListen.returnsToListen c = true := by
      rw [← backSame]
      exact Library.ok_inj ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM _).symm.trans back)
    refine ⟨fun _ => ⟨fun h1 => ?_, fun _ => rfl,
        fun h3 => absurd ⟨synRcvd, Or.inr ((TcpLayerReturnsToListen.returnsToListen_iff c).mp backs)⟩ h3⟩,
      fun z => absurd r2Run (by rw [notR2Of _ (elapsedOf elapsedRun) z]; exact Bool.false_ne_true),
      fun cond => ?_, defaults⟩
    · exfalso
      have : (c.reopen.from_tw && c.reopen.saved.isSome) = true := by
        rw [h1.2.1, h1.2.2]; rfl
      exact absurd (notRestored.symm.trans this) Bool.false_ne_true
    · obtain ⟨a1, a2, a3⟩ := advised_r1 c (r1Of cond)
      exact ⟨a1, a2, fun f o =>
        ⟨(TcpLayerPassiveBackToListen.abandonedReports_kept _ _).2.2.2.2.trans (a3 f o).1,
          TcpLayerPassiveBackToListen.abandonedReports_pending_kept (a3 f o).2⟩⟩
  | close clear elapsedRun r2Run hasSaved notRestored stays notBack sendClear recvClear
      earlyClear sackedClear closeRow =>
    obtain rfl := Library.ok_inj (clear.symm.trans (clearLimitedTransmit_run iR iM eR eM c))
    have savedEq := Library.ok_inj (hasSaved.symm.trans (reopen_has_saved_eq _))
    subst savedEq
    have backEq := Library.ok_inj ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM _).symm.trans stays)
    have marks := TcpLayerRtoOutcomes.aborted_marks iR iM eR eM (advised (clearLimitedTransmit c)) c'
      sendClear recvClear earlyClear sackedClear closeRow
    refine ⟨fun _ => ⟨fun h1 => ?_, fun h2 => ?_,
        fun _ => ⟨marks.closed, marks.aborted, marks.pending, marks.send_empty, marks.recv_empty,
          marks.early_empty, marks.sacked_empty⟩⟩,
      fun z => absurd r2Run (by rw [notR2Of _ (elapsedOf elapsedRun) z]; exact Bool.false_ne_true),
      fun cond => ?_, defaults⟩
    · exfalso
      have : ((TcpLayerStateRead.synReceived c.incarnation.state && c.reopen.from_tw) &&
          c.reopen.saved.isSome) = true := by
        rw [h1.1, h1.2.1, h1.2.2]; rfl
      exact absurd (notRestored.symm.trans this) Bool.false_ne_true
    · exfalso
      have : (TcpLayerStateRead.synReceived c.incarnation.state &&
          TcpLayerReturnsToListen.returnsToListen (advised (clearLimitedTransmit c))) = true := by
        rw [h2.1, backSame, (TcpLayerReturnsToListen.returnsToListen_iff c).mpr h2.2.2]; rfl
      rw [backEq] at this
      exact absurd (notBack.symm.trans this) Bool.false_ne_true
    · obtain ⟨a1, a2, a3⟩ := advised_r1 c (r1Of cond)
      exact ⟨marks.r1_advised.trans a1, marks.advice_owed.trans a2, fun f o =>
        ⟨marks.r1_report.trans (a3 f o).1, marks.pending⟩⟩
  | waitingFirst clear elapsedRun notR2 _ backoff =>
    obtain rfl := Library.ok_inj (clear.symm.trans (clearLimitedTransmit_run iR iM eR eM c))
    obtain ⟨state, -, -, -, -, -, -, -, -, -, retrans, reportsSame⟩ :=
      TcpLayerRtoOutcomes.backoff_frame iR iM eR eM (advised (clearLimitedTransmit c)) c' now _ backoff
    refine ⟨fun cond => absurd notR2 (by rw [r2Of _ (elapsedOf elapsedRun) cond]; exact fun e => Bool.noConfusion e),
      fun _ => state, fun cond => ?_, defaults⟩
    obtain ⟨a1, a2, a3⟩ := advised_r1 c (r1Of cond)
    refine ⟨by rw [retrans]; exact a1, by rw [retrans]; exact a2, fun f o => ?_⟩
    rw [reportsSame]
    exact a3 f o
  | retransmit clear elapsedRun notR2 _ _ _ _ _ refresh _ _ _ =>
    obtain rfl := Library.ok_inj (clear.symm.trans (clearLimitedTransmit_run iR iM eR eM c))
    obtain ⟨mask, maskRun⟩ := refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans maskRun)
    refine ⟨fun cond => absurd notR2 (by rw [r2Of _ (elapsedOf elapsedRun) cond]; exact fun e => Bool.noConfusion e),
      fun _ => rfl, fun cond => ?_, defaults⟩
    exact advised_r1 c (r1Of cond)

end TcpLayerTier1
