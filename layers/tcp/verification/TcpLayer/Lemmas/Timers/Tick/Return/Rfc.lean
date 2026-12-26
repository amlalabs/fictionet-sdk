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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.CloseRfc.EndpointTraceUntimedAndNoPendingAppendTimerClose
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Bridges.UnaEqNxtCongClean
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.R2.Rfc
import TcpLayer.Lemmas.Timers.Tick.Return.Ended
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # Phase 4 (`TcpLayerTopTimersTickReturnRfc`): the RFC side of an R2 return

RFC 9293 section 3.8.3 and section 3.10.7.4 ("If this connection was initiated with a passive
OPEN ... return this connection to LISTEN state"): a SYN-RECEIVED connection whose SYN,ACK
went unacknowledged until R2 is ended by the timeout (`.closed t .toListenTimeout`), after the
R1 negative advice (and the R1 report the first time with reports on) and the expiry.

* `hut_false_of_idleNoClose`: the user timeout has not expired in the log when `idle_due`
  did not close the row.
* `no_pa_of_syn_pa`, `ece_ok_of_retransmit_due`: two premises of `r2_timeout_close_rfc` read
  off the row (as the close helper's `TcpLayerTopTimersTickCloseR2.tick_row_r2_rel` reads them).
* `r2ToListen_cond`: the log of a SYN-RECEIVED row whose R2 threshold is reached meets the
  close conditions `TimerCloseCond .r2ToListen`.
* `return_entries_rfc`: the record's log grown by `retAll t fresh` meets the endpoint rules
  (`r2_r1_prefix_rfc` when the report is fresh, `r2_negAdv_rfc` when it is not).

The unanswered-probe premise is `hsyn_pa` (no answered probe while SND.UNA = ISS).
The SYN stall clock includes a retained first lower handoff when one occurred.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond timerCloseEntries
  proj_timerCloseEntries endpointTraceUntimed_and_noPending_append_timer_close
  validTraceUntimed_snoc_closed)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnReads (closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickReturnRfc

section

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- No probe answered while SND.UNA = ISS, read off the row (`alive_sync`). -/
theorem no_pa_of_syn_pa (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) (live : row.state ≠ .TimeWait)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false := fun hsyn => by
  cases hpa : probesAnswered inc.agreed inc.proto
  · rfl
  · exact absurd (((hrm.alive_sync hft).2.2.1 live).mpr hpa) (hsyn_pa hft hsyn)

/-- An ECN reaction's RTO has run out once the retransmission timer is due (`ecn_sync`). -/
theorem ece_ok_of_retransmit_due (now : U64) (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) (hnot_tw : row.state ≠ conn.State.TimeWait)
    (hret : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val) :
    ∀ i x m, (entries inc.log)[i]? = some (.received x m) → x.d.action = .process →
      x.seg.header.flags.ece = true → ecnMayMark (proj ((entries inc.log).take i)) = true →
      reducedThisWindow inc.agreed ((entries inc.log).take i) = false →
      ∀ c, congestionNow ((entries inc.log).take i) = some c → c.cwnd ≤ c.smss →
      (∀ j, i < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
        (e'.ecnHoldExpiry? = none)) →
      (x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i ≤
        (now.val : Rat) := by
  intro i x m hi ha hece hecn hred c hc hcwnd hno_te
  obtain ⟨_, hle, _⟩ := (hrm.ecn_sync hft).2.2.2.2.2.2.2.1 hnot_tw i x m hi ha hece hecn
    hred c hc hcwnd hno_te
  have hrn : (row.timers.retransmit.val : Rat) ≤ (now.val : Rat) := by exact_mod_cast hret.1
  exact (ecnDeadline_le_of_finite hret.2 hle).trans hrn

/-- The user timeout has not expired in the log of a SYN-RECEIVED row `idle_due` did not
close (`IdleNoClose`). -/
theorem hut_false_of_idleNoClose (now : U64)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynReceived)
    (huna_iss : row.send.una = row.send.iss)
    (huna : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hut_ms : row.user_timeout_ms = seq.FAR ∨
      (1 ≤ row.user_timeout_ms.val ∧ row.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hidle_off : row.idle = conn.Idle.Off ↔
      (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR))
    (hut_exact : row.idle = conn.Idle.On → row.user_timeout_at.val = userTimeoutDeadline row)
    (hno : TcpLayerTopTimersTickCalmIdle.IdleNoClose row now)
    (hho_rel : TcpEffect.halfOpenPassive row = true → relistens inc.agreed inc.proto = true)
    (hcnt_zero : TcpEffect.halfOpenPassive row = true →
      row.send.una.val < row.send.max.val →
      row.retrans.retransmissions = 0#u8 →
      retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) = 0)
    (hrto_due : TcpEffect.halfOpenPassive row = true →
      row.retrans.retransmissions ≠ 0#u8 →
      TcpEffect.resendLeft row = false →
      (TcpEffect.resendUntil row).val ≤ now.val ∧ (TcpEffect.resendUntil row).val < seq.FAR.val) :
    userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hntw : row.state ≠ conn.State.TimeWait := by rw [hst]; exact fun h => by cases h
  have hiss : row.send.iss.val ≤ row.send.una.val := by rw [huna_iss]
  refine TcpLayerTopTimersTickRow.userTimeoutExpiredAt_eq_false_of_not_reached now hrm hft hntw
    hiss huna hdiff hidle_off hut_exact
    (fun hon hlt => ((hrm.retrans_sync hft hlt).2.1 hon)) hno.1 ?_ hho_rel hcnt_zero
    fun half some_ gone => .inr (hrto_due half some_ gone)
  intro hfar hms hlt hnot_ho heq
  apply hno.2.1
  have hF := seq.FAR_val
  have hms_lt : row.user_timeout_ms.val < seq.FAR.val := by
    rcases hut_ms with h | ⟨_, h⟩
    · exact absurd h hms
    · omega
  refine ⟨hfar, hms_lt, hft, hntw, fun ⟨_, _, h⟩ => ?_, hnot_ho, hlt, ?_⟩
  · rw [huna_iss] at h; exact Nat.lt_irrefl _ h
  · rw [hfar]; omega

/-- The SYN-RECEIVED log's phase. -/
theorem phase_syn_recv (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynReceived) :
    phase inc.agreed (proj (entries inc.log)) = .synReceived := by
  show phase inc.agreed inc.proto = .synReceived
  rw [hrm.phase_eq]; simp [rowPhase, hst]

/-- SND.UNA = ISS in the log's send state (`synAcked` is off). -/
theorem synAcked_iff (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynReceived) (huna_iss : row.send.una = row.send.iss)
    (hmax : row.send.una.val < row.send.max.val) :
    (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hss := hrm.snd_sync hft (by rw [← huna_iss]; exact hmax)
  rw [hss.2.2.2.1]
  exact ⟨fun _ => huna_iss, fun h => by rw [h]; simp⟩

/-- **The R2 close conditions of a SYN-RECEIVED log** (`TimerCloseCond .r2ToListen`): the R2
conditions of `r2_timeout_close_rfc`, and the log returns to LISTEN (`relistens`). -/
theorem r2ToListen_cond (now : U64)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynReceived)
    (hrel : relistens inc.agreed inc.proto = true)
    (huna_iss : row.send.una = row.send.iss)
    (hmax : row.send.una.val < row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hr2s : row.retrans.r2_syn_ms = conn.r2SynMs)
    (hsyn_no_pa : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false)
    (hut_false : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false)
    (hece_ok : ∀ i x m, (entries inc.log)[i]? = some (.received x m) → x.d.action = .process →
      x.seg.header.flags.ece = true → ecnMayMark (proj ((entries inc.log).take i)) = true →
      reducedThisWindow inc.agreed ((entries inc.log).take i) = false →
      ∀ c, congestionNow ((entries inc.log).take i) = some c → c.cwnd ≤ c.smss →
      (∀ j, i < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
        (e'.ecnHoldExpiry? = none)) →
      (x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i ≤ (now.val : Rat))
    (logicalClock : ordinaryRtoStallSince inc.agreed (entries inc.log)
      (UInt32.ofNat row.send.una.val) = some row.retrans.retry_since.val)
    (hcount : 4 ≤ retransmissionTimeouts inc.agreed
      (entries inc.log ++ [.timerExpired now.val]) (UInt32.ofNat row.send.una.val))
    (hr2_hit : R2Hit row now) :
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .r2ToListen := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hiss : row.send.iss.val ≤ row.send.una.val := Nat.le_of_eq (congrArg UScalar.val huna_iss.symm)
  let y := UInt32.ofNat row.send.una.val
  let tr := entries inc.log
  have owns := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm hft hiss
    (Nat.le_of_lt hmax) hdiff
  rw [ite_eq_left hmax] at owns
  change earliestOutstanding inc.agreed (proj tr) = some y at owns
  have oldest : earliestRtoPosition inc.agreed tr = some y := by simp [earliestRtoPosition, owns]
  have unacked := (synAcked_iff hrm hst huna_iss hmax).mpr huna_iss
  have unacked' : (sndState inc.agreed (proj (tr ++ [.timerExpired now.val]))).synAcked = false := by
    rw [TcpLayerTopTimersTickRfc.proj_snoc_timerExpired]
    exact unacked
  have clock' : ordinaryRtoStallSince inc.agreed (tr ++ [.timerExpired now.val]) y =
      some row.retrans.retry_since.val := by
    rw [TcpLayerTopTimersCloseRfc.snoc_timerExpired_ordinaryRtoStallSince _ _ _ _
      (TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding owns)]
    exact logicalClock
  have finite : conn.r2SynMs ≠ seq.FAR := fun same => conn.r2SynMs_lt_far.ne (congrArg UScalar.val same)
  have threshold : (thresholds tcpEndpointConfig inc.agreed tr y).2 =
      some (.timeoutsAndElapsed 4 conn.r2SynMs.val) := by
    have read := TcpLayerTopTimersRtoRfc.thresholds_of_row hrm hft hiss hmax hr2s
      (synAcked_iff hrm hst huna_iss hmax)
    change (thresholds tcpEndpointConfig inc.agreed tr y).2 = _
    rw [read]
    simp only [huna_iss, decide_true, ↓reduceIte, hr2s, finite]
  have elapsed : row.retrans.retry_since.val + conn.r2SynMs.val ≤ now.val := by
    have read := hr2_hit.2.2.2.1
    simp only [huna_iss, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, hr2s] at read
    have := conn.r2SynMs_val
    omega
  refine ⟨⟨hut_false, ⟨{
    sequence := y, threshold := .timeoutsAndElapsed 4 conn.r2SynMs.val
    probes_unanswered := hsyn_no_pa huna_iss, selected_position := oldest
    selected_threshold := threshold, threshold_reached := ?_, syn_floor := ?_
  }⟩, ?_⟩, hrel⟩
  · rw [reached_timeoutsAndElapsed, reached_elapsed_of_syn_unacked _ _ _ _ _ unacked', clock']
    change (decide (4 ≤ retransmissionTimeouts inc.agreed (tr ++ [.timerExpired now.val]) y) &&
      decide (row.retrans.retry_since.val + conn.r2SynMs.val ≤ now.val)) = true
    rw [decide_eq_true hcount, decide_eq_true elapsed]
    rfl
  · intro _ first since
    rw [clock'] at since
    obtain rfl := Option.some.inj since
    have := conn.r2SynMs_val
    omega
  · intro i x m read process echo marked fresh c current small later
    apply hece_ok i x m read process echo marked fresh c current small
    intro j earlier within entry atIndex
    have active := later j earlier within entry atIndex
    cases entry <;> exact active

/-- **The entries of an R2 return meet the endpoint rules.** -/
theorem return_entries_rfc {config : memory.Config} {key : Std.Array U8 32#usize} {net : Network}
    (now : U64) (fresh : Bool)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynReceived)
    (hrel : relistens inc.agreed inc.proto = true)
    (huna_iss : row.send.una = row.send.iss)
    (hmax : row.send.una.val < row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hr2s : row.retrans.r2_syn_ms = conn.r2SynMs)
    (hsyn_no_pa : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false)
    (hut_false : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false)
    (hece_ok : ∀ i x m, (entries inc.log)[i]? = some (.received x m) → x.d.action = .process →
      x.seg.header.flags.ece = true → ecnMayMark (proj ((entries inc.log).take i)) = true →
      reducedThisWindow inc.agreed ((entries inc.log).take i) = false →
      ∀ c, congestionNow ((entries inc.log).take i) = some c → c.cwnd ≤ c.smss →
      (∀ j, i < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
        (e'.ecnHoldExpiry? = none)) →
      (x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i ≤ (now.val : Rat))
    (logicalClock : ordinaryRtoStallSince inc.agreed (entries inc.log)
      (UInt32.ofNat row.send.una.val) = some row.retrans.retry_since.val)
    (hcount : 4 ≤ retransmissionTimeouts inc.agreed
      (entries inc.log ++ [.timerExpired now.val]) (UInt32.ofNat row.send.una.val))
    (hr2_hit : R2Hit row now)
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (htr0 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt))
    (htimes : ∀ x ∈ entries inc.log, x.time ≤ now.val) :
    EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log ++ retAll now.val fresh) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ retAll now.val fresh) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
    RetransmittedOnExpiry inc.agreed (entries inc.log ++ retAll now.val fresh) ∧
    ActiveOpenSentOk net inc.agreed (entries inc.log ++ retAll now.val fresh) := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hiss : row.send.iss.val ≤ row.send.una.val := Nat.le_of_eq (congrArg UScalar.val huna_iss.symm)
  have hsa := synAcked_iff hrm hst huna_iss hmax
  have hcond := r2ToListen_cond now hrm hst hrel huna_iss hmax hdiff
    hr2s hsyn_no_pa hut_false hece_ok logicalClock hcount hr2_hit
  have htw : timeWait inc.agreed inc.proto = false := by
    have h := (hrm.state_sync hft).1; rw [hst] at h; exact h
  have hla : lastAck inc.agreed inc.proto = false := by
    have h := (hrm.state_sync hft).2.2.1; rw [hst] at h; exact h
  have heo := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm hft hiss
    (Nat.le_of_lt hmax) hdiff
  rw [ite_eq_left hmax] at heo
  change earliestOutstanding inc.agreed (proj (entries inc.log)) =
    some (UInt32.ofNat row.send.una.val) at heo
  have wirePosition := TcpLayerTopTimersTickCloseR2Rfc.wirePosition_of_earliestOutstanding
    inc.agreed (entries inc.log) heo
  -- the R1 prefix: negative advice, and the report when fresh
  obtain ⟨pfx, hpfx, htr1, hno1, hproj1, ht1, hcond1, hab⟩ : ∃ pfx : List (Entry Msg),
      retAll now.val fresh = pfx ++ timerCloseEntries now.val .r2ToListen ∧
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
        inc.agreed (entries inc.log ++ pfx) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log ++ pfx)
        inc.start.isReopened (inc.own.any Ev.isRebuilt) ∧
      proj (entries inc.log ++ pfx) = proj (entries inc.log) ∧
      (∀ y ∈ entries inc.log ++ pfx, y.time ≤ now.val) ∧
      TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log ++ pfx) now.val .r2ToListen ∧
      pfx.any Entry.abortCall = false := by
    cases fresh with
    | false =>
      obtain ⟨h1, h2, h3, h4, _, h6⟩ := TcpLayerTopTimersTickCloseR2Rfc.r2_negAdv_rfc
        (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig inc.agreed (entries inc.log)
        inc.start.isReopened now.val htr0 hrm.no_pending_obl htimes wirePosition
      exact ⟨[.negativeAdvice now.val], rfl, (by exact_flag h1), h2, h3, h4, h6 .r2ToListen (Or.inr rfl) hcond, rfl⟩
    | true =>
      have hth := TcpLayerTopTimersRtoRfc.thresholds_of_row hrm hft hiss hmax hr2s hsa
      have position : earliestRtoPosition inc.agreed (entries inc.log) =
          some (UInt32.ofNat row.send.una.val) := by
        simp [earliestRtoPosition, heo]
      have hr1c : ∃ y, outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
          reached inc.agreed (entries inc.log) y now.val
            (thresholds tcpEndpointConfig inc.agreed (entries inc.log) y).1 = true ∧
          probesAnswered inc.agreed (proj (entries inc.log)) = false := by
        refine ⟨UInt32.ofNat row.send.una.val,
          TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding heo, ?_,
          hsyn_no_pa huna_iss⟩
        rw [hth]
        change decide (3 ≤ retransmissionTimeouts inc.agreed (entries inc.log)
          (UInt32.ofNat row.send.una.val)) = true
        rw [retransmissionTimeouts_snoc_timeout, position] at hcount
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcount
        apply decide_eq_true
        split at hcount <;> omega
      obtain ⟨h1, h2, h3, h4, _, h6⟩ := TcpLayerTopTimersTickBridges.r2_r1_prefix_rfc
        (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log) inc.start.isReopened now.val htr0 hrm.no_pending_obl htimes hr1c wirePosition
      exact ⟨[.negativeAdvice now.val, .report now.val .excessiveRetransmission], rfl, (by exact_flag h1), h2, h3,
        h4, h6 .r2ToListen (Or.inr rfl) hcond, rfl⟩
  have hno_abort : (entries inc.log ++ pfx).any Entry.abortCall = false := by
    rw [List.any_append, hrm.no_abort_call, hab]; rfl
  have hvalid' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 inc.agreed
      (proj ((entries inc.log ++ pfx) ++ timerCloseEntries now.val .r2ToListen)) := by
    rw [proj_timerCloseEntries, hproj1]
    refine validTraceUntimed_snoc_closed _ _ net 0 inc.agreed inc.proto now.val .toListenTimeout
      htr0.2.2.2.2.1 (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj htimes) hrm.not_ended
      hrm.not_awaiting_rst hrm.not_pending_abort (fun h _ => by rw [hla] at h; cases h)
      (fun h _ => by rw [htw] at h; cases h) ?_
    simp only [CloseOk]
    exact hrel
  obtain ⟨e1, e2, _, _, _, e6, e7⟩ := endpointTraceUntimed_and_noPending_append_timer_close
    (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig inc.agreed
    (entries inc.log ++ pfx) inc.start.isReopened now.val .r2ToListen htr1 (by exact_flag hno1) ht1 hno_abort
    hvalid' hcond1
  rw [hpfx, ← List.append_assoc]
  exact ⟨(by exact_flag e1), (by exact_flag e2), e6, e7⟩

end

end TcpLayerTopTimersTickReturnRfc

#print axioms TcpLayerTopTimersTickReturnRfc.return_entries_rfc
