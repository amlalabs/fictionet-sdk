import TcpProtoSpec.Handshake
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.FirstProbe
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries thresholds_of_row)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond)
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopTimersTickRto (rtoExpiryCount)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoCond

section
variable {B E : Type}

/-! # Phase 4 (`TcpLayerTopTimersTickRtoCond`): the RFC conditions of an RTO backoff

`retransmit_timeout` (`crates/layers/tcp/src/output.rs`) on a row with something outstanding
that does not reach R2 backs the timer off. The connection's endpoint log grows by
`rtoBackoffEntries` (`TcpLayerTopTimersRtoRfc`): the expiry, then, each when the Rust
does it, the congestion response, the CWR reduction, negative advice and the R1 report.
`rtoEntries` fixes which optional entries are logged, read off the row before the
timeout:

* `.congestion`: the Rust applies `congestion::timeout` or
  `cubic_timeout`, once the connection is established (before that the protocol log
  has no congestion state to match, `RowMatchesInc.cong_sync`);
* `.cwndReduced`: once ECT was sent (the Rust raises
  `ecn.cwr_owed` with ECN on, RFC 3168 §6.1.2);
* `.negativeAdvice`: R1 reached (`rtoR1Hit`, RFC 9293 §3.8.3 (b));
* `.report .excessiveRetransmission`: R1 reached the first time in the stall
  (`r1_advised = false`) with reports on (RFC 9293 §3.8.3 (e)).

This module proves the conditions `rto_backoff_burst_rfc` takes, from the row:
* `rto_te_cond`: the expiry (`TimerAuxCond .timerExpired`): R2 is not reached unless the
  probe was answered, the user timeout is not due, and every unanswered reaction to ECE
  is one RTO old;
* `timeout_step_ok`, `rto_cong_cond`: the congestion response (RFC 5681 §3.1 eq. 4,
  RFC 9438 §4.6);
* `rto_r1_cond`: the R1 report;
* `ne_timeWait_of_outstanding`: a TIME-WAIT row has nothing outstanding.

`SynNoProbeAnswered` names the absence of answered probes while the local SYN is
unacknowledged. The SYN stall and its first transmission agree by the send-state fold.
-/

/-- `retransmit_timeout`'s `syn`: the SYN is the oldest unacknowledged octet. -/
def rtoSyn (r : conn.Conn B E) : Bool := decide (r.send.una = r.send.iss)

/-- `retransmit_timeout`'s `zwp`: a zero-window probe is outstanding. -/
def rtoZwp (r : conn.Conn B E) : Bool := !rtoSyn r && (r.send.window == 0#u64)

/-- The start of the stall `retransmit_timeout` measures. -/
def rtoSince (r : conn.Conn B E) : U64 :=
  if rtoZwp r then r.retrans.probe_since else r.retrans.retry_since

/-- `retransmit_timeout`'s `zwp_answered`. -/
def rtoZwpAnswered (r : conn.Conn B E) : Bool :=
  decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64) &&
    TcpEffect.resendAnswered r

/-- R1 reached in `retransmit_timeout`. -/
def rtoR1Hit (r : conn.Conn B E) (_now : U64) : Bool :=
  decide ((rtoSince r).val < seq.FAR.val) &&
    decide (conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount r).val) && !rtoZwpAnswered r

/-- The R1 report is queued: R1 reached the first time in the stall, reports on. -/
def rtoR1Report (r : conn.Conn B E) (now : U64) : Bool :=
  rtoR1Hit r now && !r.retrans.r1_advised &&
    (match r.settings.reports with | .On => true | .Off => false)

/-- The congestion entry of an RTO backoff: the variables after the timeout `c'`,
on an established connection. -/
def rtoCong (inc : Inc Msg) (c' : congestion.Congestion) :
    Option CongestionVars :=
  if established inc.agreed inc.proto = true
  then some ⟨c'.cwnd.val, c'.ssthresh.val, c'.mss.val⟩ else none

/-- The entries an RTO backoff of the row `r` (before the timeout) logs at `now` for
the connection log `inc`, with `c'` the congestion state after the timeout. -/
def rtoEntries (inc : Inc Msg) (r : conn.Conn B E) (c' : congestion.Congestion) (now : U64) :
    List (Entry Msg) :=
  rtoBackoffEntries now.val (rtoCong inc c') (ectEver inc.proto)
    (rtoR1Hit r now) (rtoR1Report r now)

theorem rtoZwpAnswered_iff (r : conn.Conn B E) :
    rtoZwpAnswered r = true ↔
      (r.send.una ≠ r.send.iss ∧ r.send.window = 0#u64 ∧ TcpEffect.resendAnswered r = true) := by
  unfold rtoZwpAnswered
  cases TcpEffect.resendAnswered r <;> simp

theorem rtoR1Hit_iff (r : conn.Conn B E) (now : U64) :
    rtoR1Hit r now = true ↔
      ((rtoSince r).val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount r).val ∧
        ¬ (r.send.una ≠ r.send.iss ∧ r.send.window = 0#u64 ∧
          TcpEffect.resendAnswered r = true)) := by
  unfold rtoR1Hit
  rw [← rtoZwpAnswered_iff]
  simp

end

/-- While the SYN is unacknowledged no zero-window probe has been answered.
This names the premise `hsyn_no_pa` of
`TcpLayerTopTimersRtoRfc.r2_timeout_close_rfc`. -/
def SynNoProbeAnswered {Bf Rn : Type} (r : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  r.send.una = r.send.iss → probesAnswered inc.agreed inc.proto = false

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The SYN is acknowledged in the protocol log exactly when SND.UNA moved past ISS. -/
theorem synAcked_false_iff (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val) :
    (sndState inc.agreed inc.proto).synAcked = false ↔ r.send.una = r.send.iss :=
  hrm.synAcked_false_iff hft hiss hlt

/-- **The RFC conditions of the expiry** (`TimerAuxCond .timerExpired`) of an RTO
backoff. R2: when the stall of SND.UNA reached R2 the zero-window probe was answered
(`¬ R2Hit`, `RowMatchesInc.alive_sync`); when `rtoSince r = seq.FAR` (e.g. after
`zwp_acked`), `rtoStallSince = none` so R2 elapsed is not reached; ECE:
`RowMatchesInc.ecn_sync` puts every unanswered reaction one RTO before the timer,
which is reached. -/
theorem rto_te_cond {net : Network} {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hntw : r.state ≠ .TimeWait)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hr2s : r.retrans.r2_syn_ms = conn.r2SynMs)
    (hcount : (rtoExpiryCount r).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (UInt32.ofNat r.send.una.val)) U8.max)
    (logicalClock : rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat r.send.una.val) =
      if rtoSince r = seq.FAR then none else some (rtoSince r).val)
    (hret : r.timers.retransmit.val ≤ now.val)
    (finite : r.timers.retransmit ≠ seq.FAR)
    (hut : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false)
    (hnr2 : ¬ R2Hit r now)
    (inTime : TcpLayerExpiryInTime.ExpiryInTime tcpEndpointConfig.rto inc.agreed (entries inc.log) now.val) :
    TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log) now.val .timerExpired := by
  have hsa := synAcked_false_iff hrm hft hiss hlt
  have flight : r.incarnation.send.una.val < r.incarnation.send.max.val := hlt
  have heo := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm hft hiss
    (Nat.le_of_lt flight) hdiff
  simp only [flight, ↓reduceIte] at heo
  refine ⟨hut, ?_, ?_, fun put => (nomatch (probePutOff_of_outstanding
    (Option.isSome_iff_exists.mpr ⟨_, heo⟩)).symm.trans put), inTime⟩
  · intro y hy r2 hth hreach
    have hproj : proj (entries inc.log) = inc.proto := rfl
    have position : earliestRtoPosition inc.agreed (entries inc.log) =
        some (UInt32.ofNat r.send.una.val) := by
      simp [earliestRtoPosition, hproj, heo]
    rw [position] at hy
    obtain rfl := Option.some.inj hy
    have hth' := thresholds_of_row hrm hft hiss hlt hr2s hsa
    dsimp only at hth'
    rw [hth'] at hth
    set R : U64 := if decide (r.send.una = r.send.iss) = true then r.retrans.r2_syn_ms
      else r.settings.r2_ms with hR
    by_cases hRf : R = seq.FAR
    · simp only [hRf, ↓reduceIte] at hth
      cases hth
    simp only [hRf, ↓reduceIte, Option.some.injEq] at hth
    subst hth
    have hRlt : R.val < seq.FAR.val := by
      have hb := R.hBounds
      have hne : R.val ≠ seq.FAR.val := fun h => hRf (UScalar.eq_of_val_eq h)
      rw [seq.FAR_val] at hne ⊢
      dsimp only [UScalar.max, UScalarTy.numBits] at hb
      omega
    let pos := UInt32.ofNat r.send.una.val
    let tr := entries inc.log
    have out : outstanding (sndState inc.agreed (proj tr)) pos = true :=
      TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding heo
    change r2ReachedAtTimeout inc.agreed tr pos now.val (.timeoutsAndElapsed 4 R.val) = true at hreach
    change reached inc.agreed (tr ++ [.timerExpired now.val]) pos now.val
      (.timeoutsAndElapsed 4 R.val) = true at hreach
    rw [reached_timeoutsAndElapsed, reached_elapsed_snoc_timeout _ _ _ _ _ out] at hreach
    rw [Bool.and_eq_true] at hreach
    obtain ⟨after, time⟩ := hreach
    change decide (4 ≤ retransmissionTimeouts inc.agreed (tr ++ [.timerExpired now.val]) pos) =
      true at after
    have count : conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount r).val := by
      rw [hcount]
      have countCeiling : (4 : Nat) ≤ U8.max := by
        norm_num [U8.max, UScalar.max, U8.numBits, UScalarTy.numBits]
      have bound := of_decide_eq_true after
      change (4 : Nat) ≤ retransmissionTimeouts inc.agreed
        (entries inc.log ++ [.timerExpired now.val]) (UInt32.ofNat r.send.una.val) at bound
      have native : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
      rw [native]
      omega
    change (rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat r.send.una.val)).any
      (fun f => decide (f + R.val ≤ now.val)) = true at time
    rw [logicalClock] at time
    by_cases hfar : rtoSince r = seq.FAR
    · simp [hfar] at time
    · simp only [hfar, ↓reduceIte, Option.any_some, decide_eq_true_eq] at time
      have stallFinite : (rtoSince r).val < seq.FAR.val := by
        have hb := (rtoSince r).hBounds
        have hne : (rtoSince r).val ≠ seq.FAR.val := fun hv => hfar (UScalar.eq_of_val_eq hv)
        rw [seq.FAR_val] at hne ⊢
        dsimp only [UScalar.max, UScalarTy.numBits] at hb
        omega
      have elapsed : R.val ≤ now.val - (rtoSince r).val := by omega
      by_contra hpa
      apply hnr2
      unfold R2Hit
      dsimp only
      refine ⟨stallFinite, count, hRlt, elapsed, fun hz => hpa ?_⟩
      exact ((hrm.alive_sync hft).2.2.1 hntw).mp ⟨hz.2.1, (TcpEffect.resendAnswered_iff.mp hz.2.2).1⟩
  · intro i x m' _ hget hact hece hmay hred c hc hcwnd hno
    obtain ⟨_, _, _, _, _, _, _, e9, _⟩ := hrm.ecn_sync hft
    have capped := (e9 hntw i x m' hget hact hece hmay hred c hc hcwnd
      (fun j h1 h2 e' he => by
        have hx := hno j h1 h2 e' he
        cases e' <;> exact hx)).2.1
    have deadlineFinite : r.timers.retransmit.val < seq.FAR.val :=
      lt_of_le_of_ne (TcpLayerTopTimersTickRow.u64_val_le_far _)
        (fun equal => finite (UScalar.eq_of_val_eq equal))
    have h := ecnDeadline_le_of_finite deadlineFinite capped
    have hr : ((r.timers.retransmit.val : Nat) : Rat) ≤ ((now.val : Nat) : Rat) := by
      exact_mod_cast hret
    exact le_trans h hr

/-- **The R1 report's condition**: R1 reached at SND.UNA with no probe answered. -/
theorem rto_r1_cond {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hntw : r.state ≠ .TimeWait)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hr2s : r.retrans.r2_syn_ms = conn.r2SynMs)
    (hcount : (rtoExpiryCount r).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (UInt32.ofNat r.send.una.val)) U8.max)
    (hsyn_no_pa : SynNoProbeAnswered r inc)
    (hhit : rtoR1Hit r now = true) :
    let y := UInt32.ofNat r.send.una.val
    earliestOutstanding inc.agreed (proj (entries inc.log)) = some y ∧
      reached inc.agreed (entries inc.log ++ [.timerExpired now.val]) y now.val
        (thresholds tcpEndpointConfig inc.agreed (entries inc.log) y).1 = true ∧
      probesAnswered inc.agreed (proj (entries inc.log)) = false := by
  have hsa := synAcked_false_iff hrm hft hiss hlt
  obtain ⟨_, counted, hs3⟩ := (rtoR1Hit_iff r now).mp hhit
  have flight : r.incarnation.send.una.val < r.incarnation.send.max.val := hlt
  have heo := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm hft hiss
    (Nat.le_of_lt flight) hdiff
  simp only [flight, ↓reduceIte] at heo
  refine ⟨heo, ?_, ?_⟩
  · have threshold := thresholds_of_row hrm hft hiss hlt hr2s hsa
    dsimp only at threshold
    rw [threshold]
    dsimp only
    rw [TcpLayerTopTimersRtoRfc.reached_r1_of_native_count _ _ _ _ _ hcount]
    have native : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
    rw [native] at counted
    exact decide_eq_true counted
  · change probesAnswered inc.agreed inc.proto = false
    by_cases hs : r.send.una = r.send.iss
    · exact hsyn_no_pa hs
    · cases hpa : probesAnswered inc.agreed inc.proto with
      | false => rfl
      | true =>
        obtain ⟨hw, hp⟩ := ((hrm.alive_sync hft).2.2.1 hntw).mpr hpa
        exact absurd ⟨hs, hw, TcpEffect.resendAnswered_iff.mpr
          ⟨hp, fun flat => flight.ne (congrArg UScalar.val flat).symm⟩⟩ hs3

end

/-- **A timeout's congestion step** (RFC 5681 §3.1): after a `.timerExpired` with
something outstanding, cwnd at most one SMSS, and ssthresh held when the octet was
already resent by the timer, else at most the loss threshold. -/
theorem timeout_step_ok {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (pc c : CongestionVars)
    (heo : earliestOutstanding a (proj tr) ≠ none)
    (hcw : c.cwnd ≤ c.smss)
    (hss : if resentByTimer a tr then c.ssthresh = pc.ssthresh
      else c.ssthresh ≤ lossThresholdFor (cubicOn tr) (flightSize a (proj tr)) c.smss) :
    CongestionStepOk a (tr ++ [.timerExpired t]) (some pc) c := by
  have hlt : lastTrigger (tr ++ [Entry.timerExpired t]) = some (tr.length, Entry.timerExpired t) := by
    simpa using lastTrigger_of_getLast (List.getLast?_concat (l := tr) (a := Entry.timerExpired t)) rfl
  have hdrop : (tr ++ [Entry.timerExpired t]).drop (tr.length + 1) = [] :=
    List.drop_eq_nil_of_le (by simp)
  have htake : (tr ++ [Entry.timerExpired t]).take tr.length = tr := List.take_left' rfl
  unfold CongestionStepOk
  simp only [hlt, hdrop, htake, List.any_nil, Bool.not_false, Bool.false_eq_true, ↓reduceIte, heo,
    true_and]
  refine ⟨Or.inr ⟨by decide, heo⟩, ?_⟩
  exact ⟨hcw, hss⟩

#print axioms rtoR1Hit_iff
#print axioms synAcked_false_iff
#print axioms rto_te_cond
#print axioms rto_r1_cond
#print axioms timeout_step_ok

end TcpLayerTopTimersTickRtoCond
