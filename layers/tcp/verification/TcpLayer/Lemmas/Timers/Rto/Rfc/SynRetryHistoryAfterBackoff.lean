import TcpProtoSpec.SendStream
import FictionetLayerTcp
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
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.AuxRfc.EndpointTraceUntimedAndNoPendingSnocAux
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRow
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersTickRfc
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux validTraceUntimed_snoc_cwndReduced)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRtoRfc

variable {Message : Type}

/-- An actual first-segment handoff starts the same retry stall in the row and
the endpoint log. Recording the handoff contributes no timer expiry. -/
theorem arm_deferred_first_trace_count {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row armed : conn.Conn B E) (plan : output.Plan) (now : U64)
    (a : Agreed) (tr : List (Entry Message))
    (ready : TcpLayerTopTimersChosen.canArmDeferredFirst row plan = true)
    (run : output.Conn.arm_deferred_first bR bM eR eM row plan now = ok armed)
    (noFlight : earliestOutstanding a (proj tr) = none)
    (noDeferred : deferredRtoOrigin a tr = none) :
    let position := UInt32.ofNat plan.seq.val
    let syn := decide (armed.incarnation.send.una = armed.incarnation.send.iss)
    let after := tr ++ [.lowerDeferred now.val position syn]
    earliestRtoPosition a after = some (UInt32.ofNat armed.incarnation.send.una.val) ∧
      ordinaryRtoStallSince a after position = some armed.incarnation.retrans.retry_since.val ∧
      armed.incarnation.retrans.retransmissions.val =
        min (retransmissionTimeouts a after position) U8.max ∧
      proj after = proj tr := by
  obtain ⟨same, _, clock, count, _⟩ :=
    TcpLayerTopTimersChosen.arm_deferred_first_count_readback bR bM eR eM row armed plan now ready run
  dsimp only
  refine ⟨?_, ?_, ?_, proj_snoc_lowerDeferred _ _ _ _⟩
  · rw [earliestRtoPosition_snoc_lowerDeferred _ _ _ _ _ noFlight noDeferred]
    rw [same]
  · rw [ordinaryRtoStallSince_snoc_lowerDeferred _ _ _ _ _ noFlight noDeferred, clock]
  · rw [retransmissionTimeouts_snoc_lowerDeferred _ _ _ _ _ noFlight noDeferred, count]
    rfl

/-- An adopted zero window is also zero in the native send row. -/
theorem send_window_zero_of_peerAckWindow_zero {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg} {base : UInt32}
    (matched : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (live : row.state ≠ .TimeWait) (issued : row.send.iss.val < row.send.max.val)
    (zero : peerAckWindow inc.agreed inc.proto = some (base, 0)) :
    row.send.window = 0#u64 := by
  unfold peerAckWindow at zero
  cases window : (sndState inc.agreed inc.proto).wnd with
  | none => rw [window] at zero; cases zero
  | some w =>
    rw [window, Option.map_some, Option.some.injEq, Prod.mk.injEq] at zero
    obtain ⟨_, _, effective⟩ := (matched.snd_sync four issued).2.2.2.2.2.1 live
      w.1 w.2.1 w.2.2 window
    have bounded := sndState_effWnd_le_wnd inc.agreed inc.proto w window
    apply UScalar.eq_of_val_eq
    change row.send.window.val = 0
    omega

#print axioms send_window_zero_of_peerAckWindow_zero

/-! ## 2. `thresholds_of_row` and `reached_of_row` -/

theorem thresholds_of_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hmax : row.send.una.val < row.send.max.val)
    (hr2s : row.retrans.r2_syn_ms = 180000#u64)
    (hsyn_acked : (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss) :
    let y := UInt32.ofNat row.send.una.val
    let r2 : U64 := if decide (row.send.una = row.send.iss) then row.retrans.r2_syn_ms else row.settings.r2_ms
    thresholds tcpEndpointConfig inc.agreed (entries inc.log) y =
      (.timeouts 3, if r2 = seq.FAR then none else some (.timeoutsAndElapsed 4 r2.val)) := by
  dsimp only
  have hss := hrm.snd_sync hft (by omega)
  have hproto : proj (entries inc.log) = inc.proto := rfl
  unfold thresholds
  dsimp only
  rw [hproto, hss.1]
  by_cases hsyn : row.send.una = row.send.iss
  · have hsa_f : (sndState inc.agreed inc.proto).synAcked = false := hsyn_acked.mpr hsyn
    have hr2_ne : (180000#u64) ≠ seq.FAR := by
      intro h
      have hv := congrArg UScalar.val h
      rw [seq.FAR_val] at hv
      have h180 : (180000#u64).val = 180000 := rfl
      omega
    simp only [hsyn, decide_true, beq_self_eq_true, hsa_f, Bool.not_false, Bool.and_true, ↓reduceIte,
      hr2s, hr2_ne, tcpEndpointConfig, r2AboveR1]
    rfl
  · have hsa_t : (sndState inc.agreed inc.proto).synAcked = true := by
      cases hs : (sndState inc.agreed inc.proto).synAcked with
      | true => rfl
      | false => exact absurd (hsyn_acked.mp hs) hsyn
    simp only [hsyn, decide_false, hsa_t, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, tcpEndpointConfig]
    have hset := hrm.settings_sync.2.2.1
    dsimp only [tcpEndpointConfig] at hset
    rw [hset]

/-- An R2 close uses the synchronized logical retry clock, including any
wait for the first lower handoff. The counted expiry applies to that same position. -/
theorem r2_timeout_close_of_logical_clock {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ conn.State.TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hmax : row.send.una.val < row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hr2s : row.retrans.r2_syn_ms = 180000#u64)
    (hsyn_acked : (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss)
    (hsyn_no_pa : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false)

    (hut_false : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false)
    (hece_ok : ∀ i x m, (entries inc.log)[i]? = some (.received x m) → x.d.action = .process →
      x.seg.header.flags.ece = true → ecnMayMark (proj ((entries inc.log).take i)) = true →
      reducedThisWindow inc.agreed ((entries inc.log).take i) = false →
      ∀ c, congestionNow ((entries inc.log).take i) = some c → c.cwnd ≤ c.smss →
      (∀ j, i < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
        (e'.ecnHoldExpiry? = none)) →
      (x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i ≤ (now.val : Rat))
    (times : ∀ e ∈ entries inc.log, e.time ≤ now.val)
    (clock : rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64
        then row.retrans.probe_since.val else row.retrans.retry_since.val))
    (hcount : 4 ≤ retransmissionTimeouts inc.agreed
      (entries inc.log ++ [.timerExpired now.val]) (UInt32.ofNat row.send.una.val))
    (hr2_hit :
      let syn : Bool := decide (row.send.una = row.send.iss)
      let zwp : Bool := !syn && (row.send.window == 0#u64)
      let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
      let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
      since.val < seq.FAR.val ∧ r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
      ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .r2Timeout := by
  dsimp only at hr2_hit
  have htw_f : timeWait inc.agreed inc.proto = false := by
    have hst := (hrm.state_sync hft).1
    cases hs : row.state with
    | TimeWait => exact absurd hs hnot_tw
    | Listen | Closed | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      rw [hs] at hst; exact hst
  refine ⟨htw_f, hut_false, ?_, fun i x m hi ha hece hecn hred c hc hcwnd hno_te =>
    hece_ok i x m hi ha hece hecn hred c hc hcwnd (fun j h1 h2 e' hj => by
      have h := hno_te j h1 h2 e' hj; cases e' <;> exact h)⟩
  set syn : Bool := decide (row.send.una = row.send.iss)
  set r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
  have hr2_ne : r2 ≠ seq.FAR := fun h => by rw [h] at hr2_hit; omega
  have hpa_f : probesAnswered inc.agreed inc.proto = false := by
    by_cases hs : row.send.una = row.send.iss
    · exact hsyn_no_pa hs
    · cases hpa : probesAnswered inc.agreed inc.proto with
      | false => rfl
      | true =>
        obtain ⟨hw, hp⟩ := ((hrm.alive_sync hft).2.2.1 hnot_tw).mpr hpa
        exact absurd ⟨hs, hw, hp⟩ hr2_hit.2.2.2
  have heo := earliestOutstanding_of_row hrm hft hiss (Nat.le_of_lt hmax) hdiff
  rw [ite_eq_left hmax] at heo
  have hth := thresholds_of_row hrm hft hiss hmax hr2s hsyn_acked
  have position : earliestRtoPosition inc.agreed (entries inc.log) =
      some (UInt32.ofNat row.send.una.val) := by
    simp [earliestRtoPosition, heo, show proj (entries inc.log) = inc.proto from rfl]
  refine ⟨{
    sequence := UInt32.ofNat row.send.una.val, threshold := .timeoutsAndElapsed 4 r2.val
    probes_unanswered := hpa_f, selected_position := position, selected_threshold := ?_
    threshold_reached := ?_, syn_floor := ?_
  }⟩
  · rw [hth]
    change (Threshold.timeouts 3,
      if r2 = seq.FAR then none else some (Threshold.timeoutsAndElapsed 4 r2.val)).2 =
        some (Threshold.timeoutsAndElapsed 4 r2.val)
    dsimp only
    rw [ite_eq_right hr2_ne]
  · have hout := TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding heo
    rw [reached_timeoutsAndElapsed, reached_elapsed_snoc_timeout _ _ _ _ _ hout,
      Bool.and_eq_true]
    refine ⟨decide_eq_true hcount, ?_⟩
    have elapsed := hr2_hit.2.2.1
    have sinceLE := rto_stall_time_le times clock
    unfold reached
    rw [clock]
    simp only [Option.any_some, decide_eq_true_eq]
    by_cases hu : row.send.una = row.send.iss <;>
      by_cases hw : row.send.window = 0#u64 <;>
      simp [syn, hu, hw] at elapsed sinceLE ⊢ <;> omega
  · intro haw f hf
    unfold awaitingSynAck at haw
    have hnsyn : (sndState inc.agreed inc.proto).synAcked = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at haw; exact haw.2
    have hsyn_eq : row.send.una = row.send.iss := hsyn_acked.mp hnsyn
    have hout := TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding heo
    rw [TcpLayerTopTimersCloseRfc.snoc_timerExpired_ordinaryRtoStallSince _ _ _ _ hout] at hf
    have ordinary : ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
        some row.retrans.retry_since.val := by
      have hnsyn' : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := hnsyn
      simpa [rtoStallSince, zeroWindowRegime, hnsyn', hsyn_eq] using clock
    rw [ordinary] at hf
    have hf_le : f ≤ row.retrans.retry_since.val := by cases hf; exact Nat.le_refl _
    have hr2_val : r2.val = 180000 := by
      simp [r2, syn, hsyn_eq, hr2s]
    have hsince_eq : (if (!syn && (row.send.window == 0#u64)) = true
        then row.retrans.probe_since else row.retrans.retry_since) = row.retrans.retry_since := by
      simp [syn, hsyn_eq]
    have hge := hr2_hit.2.2.1
    rw [hsince_eq, hr2_val] at hge
    omega

#print axioms r2_timeout_close_of_logical_clock

/-! ## 4. Branch 4 (non-closing RTO backoff) 1–5 step `AuxRfc` burst -/

/-- Exact entry list appended by a non-closing RTO backoff (`retransmit_timeout` Branch 4):
1. `.timerExpired t` (always)
2. `.congestion t c` (when `emitCong = some c`, i.e. `!zwp ∧ established`)
3. `.wire (.cwndReduced t)` (when `emitCwndRed = true`, i.e. `!zwp ∧ established ∧ ectEver`)
4. `.negativeAdvice t` (when `emitNegAdv = true`, i.e. `r1Hit`)
5. `.report t .excessiveRetransmission` (when `emitR1Rep = true`, i.e. `r1Hit ∧ !r1_advised ∧ reports.enabled = .On`) -/
private def optCongEntry {M : Type} (t : Nat) : Option CongestionVars → List (Entry M)
  | some c => [.congestion t c]
  | none => []

def rtoBackoffEntries {M : Type} (t : Nat)
    (emitCong : Option CongestionVars) (emitCwndRed emitNegAdv emitR1Rep : Bool) : List (Entry M) :=
  [.timerExpired t] ++
  optCongEntry t emitCong ++
  (if emitCwndRed then [.wire (.cwndReduced t)] else []) ++
  (if emitNegAdv then [.negativeAdvice t] else []) ++
  (if emitR1Rep then [.report t .excessiveRetransmission] else [])

theorem rtoBackoffEntries_noAckSend (t : Nat)
    (emitCong : Option CongestionVars) (emitCwndRed emitNegAdv emitR1Rep : Bool) :
    ∀ e ∈ (rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep : List (Entry Msg)),
      TcpLayerTopInv.AckSend e = false := by
  cases emitCong <;> cases emitCwndRed <;> cases emitNegAdv <;> cases emitR1Rep <;>
    simp [rtoBackoffEntries, optCongEntry, TcpLayerTopInv.AckSend]

theorem proj_rtoBackoffEntries {M : Type} (tr : List (Entry M)) (t : Nat)
    (emitCong : Option CongestionVars) (emitCwndRed emitNegAdv emitR1Rep : Bool) :
    proj (tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep) =
      if emitCwndRed then proj tr ++ [.cwndReduced t] else proj tr := by
  unfold rtoBackoffEntries
  cases emitCong <;> cases emitCwndRed <;> cases emitNegAdv <;> cases emitR1Rep <;>
    simp [optCongEntry, TcpLayerTopDataRfc.proj_append, proj, Entry.event?,
      List.filterMap_cons, List.filterMap_nil]

/-- An unacknowledged SYN's timer backoff adds one timeout. Its optional
reactions preserve the retry position, count and ordinary clock. -/
theorem syn_retry_history_after_backoff {B E : Type} (row after : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (t : Nat)
    (congestion : Option CongestionVars) (reduce advise report : Bool)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.incarnation.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat row.incarnation.send.una.val) =
      some row.incarnation.retrans.retry_since.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max)
    (unaKept : after.incarnation.send.una = row.incarnation.send.una)
    (clockKept : after.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since)
    (nativeCount : after.incarnation.retrans.retransmissions = rtoExpiryCount row) :
    let history := tr ++ rtoBackoffEntries t congestion reduce advise report
    let y := UInt32.ofNat after.incarnation.send.una.val
    earliestRtoPosition a history = some y ∧
    ordinaryRtoStallSince a history y = some after.incarnation.retrans.retry_since.val ∧
    after.incarnation.retrans.retransmissions.val = min (retransmissionTimeouts a history y) U8.max := by
  let y := UInt32.ofNat after.incarnation.send.una.val
  let finish := fun (history : List (Entry Message)) => earliestRtoPosition a history = some y ∧
    ordinaryRtoStallSince a history y = some after.incarnation.retrans.retry_since.val ∧
    after.incarnation.retrans.retransmissions.val = min (retransmissionTimeouts a history y) U8.max
  have timeout : finish (tr ++ [.timerExpired t]) := by
    refine ⟨?_, syn_retry_readback_after_expiry row after a tr t syn unacknowledged finite
      position clock count unaKept clockKept nativeCount⟩
    rw [earliestRtoPosition_snoc_timer, position]
    simp only [y, unaKept]
  have quiet (history : List (Entry Message)) (e : Entry Message)
      (aux : (∃ cong, e = .congestion t cong) ∨ e = .wire (.cwndReduced t) ∨
        e = .negativeAdvice t ∨ e = .report t .excessiveRetransmission)
      (before : finish history) : finish (history ++ [e]) := by
    have send : sndState a (proj (history ++ [e])) = sndState a (proj history) := by
      rw [TcpLayerTopDataRfc.proj_append]
      rcases aux with ⟨_, rfl⟩ | rfl | rfl | rfl <;>
        try exact congrArg (sndState a) (List.append_nil _)
      exact TcpLayerTopTimersUserTimeout.sndState_snoc_nonTxRx a (proj history) _
        (by intro _ h; cases h) (by intro _ h; cases h)
    obtain ⟨kept, time, count⟩ :=
      syn_retry_history_after_quiet_entry a history y t e (Or.inr (Or.inr aux)) send before.1
    exact ⟨kept, time.trans before.2.1, by rw [count]; exact before.2.2⟩
  have optional (history : List (Entry Message)) (enabled : Bool) (e : Entry Message)
      (aux : (∃ cong, e = .congestion t cong) ∨ e = .wire (.cwndReduced t) ∨
        e = .negativeAdvice t ∨ e = .report t .excessiveRetransmission)
      (before : finish history) : finish (history ++ (if enabled then [e] else [])) := by
    cases enabled
    · simpa using before
    · exact quiet history e aux before
  have congested : finish ((tr ++ [.timerExpired t]) ++ optCongEntry t congestion) := by
    cases congestion with
    | none => simpa [optCongEntry] using timeout
    | some c => exact quiet _ (.congestion t c) (Or.inl ⟨c, rfl⟩) timeout
  have reduced := optional _ reduce (.wire (.cwndReduced t)) (Or.inr (Or.inl rfl)) congested
  have advised := optional _ advise (.negativeAdvice t) (Or.inr (Or.inr (Or.inl rfl))) reduced
  have reported := optional _ report (.report t .excessiveRetransmission) (Or.inr (Or.inr (Or.inr rfl))) advised
  simpa only [finish, rtoBackoffEntries, List.append_assoc] using reported

private theorem rto_reaction_keeps_r1 {M : Type} (cfg : EndpointConfig)
    (a : Agreed) (tr : List (Entry M)) (e : Entry M) (y : UInt32) (t n : Nat)
    (reaction : (∃ c, e = .congestion t c) ∨
      e = .wire (.cwndReduced t) ∨ e = .negativeAdvice t)
    (position : earliestRtoPosition a tr = some y)
    (threshold : (thresholds cfg a tr y).1 = .timeouts n)
    (count : n ≤ retransmissionTimeouts a tr y) :
    earliestRtoPosition a (tr ++ [e]) = some y ∧
      (thresholds cfg a (tr ++ [e]) y).1 = .timeouts n ∧
      n ≤ retransmissionTimeouts a (tr ++ [e]) y ∧
      probesAnswered a (proj (tr ++ [e])) = probesAnswered a (proj tr) := by
  have noReceive : ∀ r m, e ≠ .received r m := by
    rcases reaction with ⟨c, rfl⟩ | rfl | rfl <;> intro r m h <;> cases h
  have noTimer : ∀ t', e ≠ .timerExpired t' := by
    rcases reaction with ⟨c, rfl⟩ | rfl | rfl <;> intro t' h <;> cases h
  have send : sndState a (proj (tr ++ [e])) = sndState a (proj tr) := by
    rw [TcpLayerTopDataRfc.proj_append]
    rcases reaction with ⟨c, rfl⟩ | rfl | rfl
    · exact congrArg (sndState a) (List.append_nil _)
    · exact TcpLayerTopTimersUserTimeout.sndState_snoc_nonTxRx a (proj tr) _
        (by intro _ h; cases h) (by intro _ h; cases h)
    · exact congrArg (sndState a) (List.append_nil _)
  have probes : probesAnswered a (proj (tr ++ [e])) = probesAnswered a (proj tr) := by
    rw [TcpLayerTopDataRfc.proj_append]
    rcases reaction with ⟨c, rfl⟩ | rfl | rfl
    · exact congrArg (probesAnswered a) (List.append_nil _)
    · exact TcpLayerTopTimersUserTimeout.probesAnswered_snoc_nonTxRx a (proj tr) _
        (by intro _ h; cases h) (by intro _ h; cases h)
    · exact congrArg (probesAnswered a) (List.append_nil _)
  have origin : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
    rcases reaction with ⟨c, rfl⟩ | rfl | rfl <;>
      unfold deferredRtoOrigin <;> rw [prefixes_snoc_local, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
  have setting : r2Now cfg (tr ++ [e]) = r2Now cfg tr := by
    unfold r2Now settingsNow
    rw [Settings.read_append]
    rcases reaction with ⟨c, rfl⟩ | rfl | rfl <;> rfl
  have keptPos : earliestRtoPosition a (tr ++ [e]) = some y := by
    unfold earliestRtoPosition earliestOutstanding at *
    simpa only [send, origin] using position
  have keptThreshold : thresholds cfg a (tr ++ [e]) y = thresholds cfg a tr y := by
    unfold thresholds
    rw [send, origin, setting]
  have keptCount := retransmissionTimeouts_snoc_other a tr y e noTimer noReceive
  rw [keptPos] at keptCount
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at keptCount
  exact ⟨keptPos, by rw [keptThreshold, threshold], by rw [keptCount]; exact count, probes⟩

private theorem rto_reactions_keep_r1 {M : Type} (cfg : EndpointConfig)
    (a : Agreed) (y : UInt32) (t n : Nat) : ∀ (ys : List (Entry M)) (xs : List (Entry M)),
    (∀ e ∈ ys, (∃ c, e = .congestion t c) ∨
      e = .wire (.cwndReduced t) ∨ e = .negativeAdvice t) →
    earliestRtoPosition a xs = some y →
    (thresholds cfg a xs y).1 = .timeouts n →
    n ≤ retransmissionTimeouts a xs y →
    probesAnswered a (proj xs) = false →
    earliestRtoPosition a (xs ++ ys) = some y ∧
    (thresholds cfg a (xs ++ ys) y).1 = .timeouts n ∧
    n ≤ retransmissionTimeouts a (xs ++ ys) y ∧
    probesAnswered a (proj (xs ++ ys)) = false := by
  intro ys
  induction ys with
  | nil => intro xs _ h1 h2 h3 h4; simpa using And.intro h1 ⟨h2, h3, h4⟩
  | cons e rest ih =>
    intro xs hall h1 h2 h3 h4
    obtain ⟨nextPos, nextThreshold, nextCount, nextProbes⟩ :=
      rto_reaction_keeps_r1 cfg a xs e y t n (hall e List.mem_cons_self) h1 h2 h3
    have kept := ih (xs ++ [e]) (fun e' he' => hall e' (List.mem_cons_of_mem e he'))
      nextPos nextThreshold nextCount (nextProbes.trans h4)
    simpa [List.append_assoc] using kept

/-- Master RFC preservation theorem for `retransmit_timeout` Branch 4 (non-closing RTO backoff):
composes up to 5 sequential `TcpLayerTopTimersAuxRfc.endpointTraceUntimed_and_noPending_snoc_aux`
steps, preserving `EndpointTraceUntimed`, `NoPendingEndpointObligations`, and
`NotInRxOrLossReaction`. -/
theorem rto_backoff_burst_rfc {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (emitCong : Option CongestionVars) (emitCwndRed emitNegAdv emitR1Rep : Bool)
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hvalid_cwnd : emitCwndRed = true →
      ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.cwndReduced t]))
    (hcond_te : TimerAuxCond net cfg a tr t .timerExpired)
    (hcond_cong : ∀ c, emitCong = some c →
      TimerAuxCond net cfg a (tr ++ [.timerExpired t]) t (.congestion c) ∧
      CongestionRecordOk (cfgOf secret) net a (tr ++ [.timerExpired t]) c)
    (hcond_r1 : emitR1Rep = true →
      ∃ y n, earliestRtoPosition a tr = some y ∧
        (thresholds cfg a tr y).1 = .timeouts n ∧
        n ≤ retransmissionTimeouts a (tr ++ [.timerExpired t]) y ∧
        probesAnswered a (proj tr) = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep) reopened offer handed cookie ∧
    NoPendingEndpointObligations cfg a
      (tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep) reopened (cookie := cookie) ∧
    NotInRxOrLossReaction
      (tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep) := by
  have hvalid0 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr) := htr.2.2.2.2.1
  -- Step 1: append `.timerExpired t`.
  have hproj1 : proj (tr ++ [.timerExpired t]) = proj tr := proj_snoc_timerExpired tr t
  obtain ⟨htr1, hno1, hbar1⟩ :=
    endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr reopened t
      .timerExpired htr (TcpProtoSpec.NoPendingEndpointObligations.withCookie hno _) ht (fun h => by cases h)
      (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj1]; exact hvalid0) hcond_te trivial
  dsimp only [TimerAuxEntry.toEntry] at htr1 hno1 hbar1
  have ht1 : ∀ y ∈ tr ++ [.timerExpired t], y.time ≤ t := by
    intro y hy; rw [List.mem_append, List.mem_singleton] at hy
    rcases hy with h | rfl; exact ht y h; exact le_refl _
  -- Step 2: optionally append `.congestion t c`.
  set tr1 := tr ++ [.timerExpired t]
  set tr2 := tr1 ++ optCongEntry t emitCong
  have hstep2 :
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened offer handed cookie ∧
      NoPendingEndpointObligations cfg a tr2 reopened ∧
      NotInRxOrLossReaction tr2 ∧
      (∀ y ∈ tr2, y.time ≤ t) ∧
      proj tr2 = proj tr ∧
      tr2[tr.length]? = some (.timerExpired t) ∧
      tr.length < tr2.length ∧
      (∀ k, tr.length < k → k < tr2.length → ∀ t', tr2[k]? ≠ some (.wire (.cwndReduced t'))) := by
    rcases Option.eq_none_or_eq_some emitCong with hc | ⟨c, hc⟩
    · have htr2_eq : tr2 = tr1 := by simp only [tr2, hc, optCongEntry, List.append_nil]
      rw [htr2_eq]
      refine ⟨htr1, hno1, hbar1, ht1, hproj1,
        by simp [tr1], by simp [tr1],
        fun k h1 h2 => by simp [tr1] at h2; omega⟩
    · have htr2_eq : tr2 = tr1 ++ [.congestion t c] := by simp only [tr2, hc, optCongEntry]
      rw [htr2_eq]
      have hproj2 : proj (tr1 ++ [.congestion t c]) = proj tr := by
        rw [TcpLayerTopDataRfc.proj_append, hproj1]; simp [proj, Entry.event?]
      obtain ⟨hcond, hrecord⟩ := hcond_cong c hc
      obtain ⟨htr2, hno2, hbar2⟩ :=
        endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr1 reopened t
          (.congestion c) htr1 hno1 ht1 (fun _ => hbar1)
          (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj2]; exact hvalid0)
          hcond hrecord
      dsimp only [TimerAuxEntry.toEntry] at htr2 hno2 hbar2
      refine ⟨htr2, hno2, hbar2, ?_, hproj2, ?_, ?_, ?_⟩
      · intro y hy; rw [List.mem_append, List.mem_singleton] at hy
        rcases hy with h | rfl; exact ht1 y h; exact le_refl _
      · rw [List.getElem?_append_left (by simp [tr1])]
        simp [tr1]
      · simp [tr1]
      · intro k h1 h2 t' hk
        have hl1 : tr1.length = tr.length + 1 := by simp [tr1]
        have hkeq : k = tr1.length := by simp only [List.length_append, List.length_singleton] at h2; omega
        subst hkeq
        simp at hk
  obtain ⟨htr2, hno2, hbar2, ht2, hproj2, hte_get2, hte_lt2, hno_cr2⟩ := hstep2
  -- Step 3: optionally append `.wire (.cwndReduced t)`.
  set tr3 := tr2 ++ (if emitCwndRed then [.wire (.cwndReduced t)] else [])
  have hstep3 :
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr3 reopened offer handed cookie ∧
      NoPendingEndpointObligations cfg a tr3 reopened ∧
      NotInRxOrLossReaction tr3 ∧
      (∀ y ∈ tr3, y.time ≤ t) ∧
      proj tr3 = (if emitCwndRed then proj tr ++ [.cwndReduced t] else proj tr) := by
    by_cases hcr : emitCwndRed = true
    · have htr3_eq : tr3 = tr2 ++ [.wire (.cwndReduced t)] := by simp only [tr3, hcr, ↓reduceIte]
      rw [htr3_eq]
      have hproj3 : proj (tr2 ++ [.wire (.cwndReduced t)]) = proj tr ++ [.cwndReduced t] := by
        rw [TcpLayerTopDataRfc.proj_append, hproj2]; rfl
      have hcond_cr : TimerAuxCond net cfg a tr2 t .cwndReduced :=
        ⟨tr.length, hte_lt2, hno_cr2, Or.inr (Or.inl ⟨t, hte_get2⟩)⟩
      obtain ⟨htr3, hno3, hbar3⟩ :=
        endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr2 reopened t
          .cwndReduced htr2 (TcpProtoSpec.NoPendingEndpointObligations.withCookie hno2 _) ht2 (fun _ => hbar2)
          (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj3]; exact hvalid_cwnd hcr) hcond_cr trivial
      dsimp only [TimerAuxEntry.toEntry] at htr3 hno3 hbar3
      refine ⟨htr3, hno3, hbar3, ?_, by simp only [hcr, ↓reduceIte]; exact hproj3⟩
      intro y hy; rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with h | rfl; exact ht2 y h; exact le_refl _
    · have hcrf : emitCwndRed = false := Bool.eq_false_iff.mpr hcr
      have htr3_eq : tr3 = tr2 := by simp only [tr3, hcrf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [htr3_eq]
      exact ⟨htr2, hno2, hbar2, ht2, by simp only [hcrf, Bool.false_eq_true, ↓reduceIte]; exact hproj2⟩
  obtain ⟨htr3, hno3, hbar3, ht3, hproj3⟩ := hstep3
  have hvalid3 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr3) := htr3.2.2.2.2.1
  -- Step 4: optionally append `.negativeAdvice t`.
  set tr4 := tr3 ++ (if emitNegAdv then [.negativeAdvice t] else [])
  have hstep4 :
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr4 reopened offer handed cookie ∧
      NoPendingEndpointObligations cfg a tr4 reopened ∧
      NotInRxOrLossReaction tr4 ∧
      (∀ y ∈ tr4, y.time ≤ t) ∧
      proj tr4 = proj tr3 := by
    by_cases hna : emitNegAdv = true
    · have htr4_eq : tr4 = tr3 ++ [.negativeAdvice t] := by simp only [tr4, hna, ↓reduceIte]
      rw [htr4_eq]
      have hproj4 : proj (tr3 ++ [.negativeAdvice t]) = proj tr3 := by
        rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
      obtain ⟨htr4, hno4, hbar4⟩ :=
        endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr3 reopened t
          .negativeAdvice htr3 (TcpProtoSpec.NoPendingEndpointObligations.withCookie hno3 _) ht3 (fun h => by cases h)
          (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj4]; exact hvalid3) trivial trivial
      dsimp only [TimerAuxEntry.toEntry] at htr4 hno4 hbar4
      refine ⟨htr4, hno4, hbar4, ?_, hproj4⟩
      intro y hy; rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with h | rfl; exact ht3 y h; exact le_refl _
    · have hnaf : emitNegAdv = false := Bool.eq_false_iff.mpr hna
      have htr4_eq : tr4 = tr3 := by simp only [tr4, hnaf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [htr4_eq]
      exact ⟨htr3, hno3, hbar3, ht3, rfl⟩
  obtain ⟨htr4, hno4, hbar4, ht4, hproj4⟩ := hstep4
  have hvalid4 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr4) := htr4.2.2.2.2.1
  -- Step 5: optionally append `.report t .excessiveRetransmission`.
  have hfinal_eq : tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep =
      tr4 ++ (if emitR1Rep then [.report t .excessiveRetransmission] else []) := by
    dsimp only [rtoBackoffEntries, tr4, tr3, tr2, tr1]
    simp only [List.append_assoc]
  rw [hfinal_eq]
  by_cases hr1 : emitR1Rep = true
  · simp only [hr1, ↓reduceIte]
    have hproj5 : proj (tr4 ++ [.report t .excessiveRetransmission]) = proj tr4 := by
      rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
    -- The expiry contributes to the count before any report is recorded.
    have htr4_eq : tr4 = tr1 ++ (optCongEntry t emitCong ++
        (if emitCwndRed then [.wire (.cwndReduced t)] else []) ++
        (if emitNegAdv then [.negativeAdvice t] else [])) := by
      dsimp only [tr4, tr3, tr2]
      simp only [List.append_assoc]
    have reactions : ∀ e ∈ (optCongEntry t emitCong ++
        (if emitCwndRed then [.wire (.cwndReduced t)] else []) ++
        (if emitNegAdv then [.negativeAdvice t] else []) : List (Entry M)),
        (∃ c, e = .congestion t c) ∨
          e = .wire (.cwndReduced t) ∨ e = .negativeAdvice t := by
      intro e he
      simp only [List.mem_append] at he
      rcases he with ((h2 | h3) | h4)
      · cases emitCong with
        | none => simp [optCongEntry] at h2
        | some c => exact Or.inl ⟨c, by simpa [optCongEntry] using h2⟩
      · cases emitCwndRed with
        | false => simp at h3
        | true => exact Or.inr (Or.inl (by simpa using h3))
      · cases emitNegAdv with
        | false => simp at h4
        | true => exact Or.inr (Or.inr (by simpa using h4))
    obtain ⟨y, n, oldest, threshold, count, answered⟩ := hcond_r1 hr1
    have oldest1 : earliestRtoPosition a tr1 = some y :=
      (earliestRtoPosition_snoc_timer a tr t).trans oldest
    have noAnswer1 : probesAnswered a (proj tr1) = false := by rw [hproj1, answered]
    have origin1 : deferredRtoOrigin a tr1 = deferredRtoOrigin a tr :=
      deferredRtoOrigin_snoc_timer a tr t
    have settings1 : r2Now cfg tr1 = r2Now cfg tr := by
      change r2Now cfg (tr ++ [.timerExpired t]) = r2Now cfg tr
      unfold r2Now settingsNow
      rw [Settings.read_append]
      rfl
    have threshold1 : thresholds cfg a tr1 y = thresholds cfg a tr y := by
      unfold thresholds
      rw [hproj1, origin1, settings1]
    obtain ⟨finalPos, finalThreshold, finalCount, finalProbes⟩ :=
      rto_reactions_keep_r1 cfg a y t n _ tr1 reactions oldest1
        (by rw [threshold1, threshold]) count noAnswer1
    rw [← htr4_eq] at finalPos finalThreshold finalCount finalProbes
    have reachedR1 : reached a tr4 y t (thresholds cfg a tr4 y).1 = true := by
      simp [finalThreshold, reached, finalCount]
    exact endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr4 reopened t
      .reportR1 htr4 (TcpProtoSpec.NoPendingEndpointObligations.withCookie hno4 _) ht4 (fun _ => hbar4)
      (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj5]; exact hvalid4)
      ⟨y, Or.inr finalPos, reachedR1, finalProbes⟩ trivial
  · have hr1f : emitR1Rep = false := Bool.eq_false_iff.mpr hr1
    simp only [hr1f, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact ⟨htr4, hno4, hbar4⟩

end TcpLayerTopTimersRtoRfc
