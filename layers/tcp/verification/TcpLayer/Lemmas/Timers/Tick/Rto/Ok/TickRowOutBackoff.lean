import FictionetLayerTcp
import TcpLayer.Lemmas.Close.NoWireCloseEntries
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Stream.Closed.Tim
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Handshake.SynRecv.Relistens
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransSyncBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.SlotInvBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.SmssLeSendMss

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond)
open TcpLayerTopTimersTickRtoShape (CongestionBackoff RtoR2Hit)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickReads (extendMany extendMany_log)
open TcpLayerTopTimersTickRto (rtoExpiryCount)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoOk

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv toHostLog_closeEvs)
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The expiry log's timer observer enters the same recovery phase as the
runtime row. The zero-window path remains outside timeout recovery. -/
theorem timer_resent_active_backoff {row : conn.Conn Bf Rn}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (four : HasFourTuple r.state) (noTimeWait : r.state ≠ .TimeWait)
    (issUna : r.send.iss.val ≤ r.send.una.val) (outstanding : r.send.una.val < r.send.max.val)
    (flight : r.send.max.val - r.send.una.val ≤ 1073741826)
    (congestion : CongestionBackoff r row.congestion) (clk : U64) (pos : UInt32) :
    (timerResentPosition inc.agreed
      (entries inc.log ++ rtoEntries inc r row.congestion clk) pos).1 =
      (match row.congestion.recovery with | .Timeout => true | _ => false) := by
  unfold rtoEntries
  rw [timerResentActive_backoff]
  change ((earliestOutstanding inc.agreed inc.proto).isSome &&
    !zeroWindowRegime inc.agreed inc.proto) = _
  have first := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm four issUna
    (Nat.le_of_lt outstanding) flight
  have synAcked := synAcked_false_iff hrm four issUna outstanding
  have phase := congestion.2.2.2.1
  change row.congestion.recovery = (if rtoZwp r then .None else .Timeout) at phase
  rw [first, ite_eq_left outstanding, phase]
  by_cases syn : r.send.una = r.send.iss
  · simp [zeroWindowRegime, synAcked.mpr syn, rtoZwp, rtoSyn, syn]
  · have acked : (sndState inc.agreed inc.proto).synAcked = true := by
      cases word : (sndState inc.agreed inc.proto).synAcked
      · exact absurd (synAcked.mp word) syn
      · rfl
    have hasWindow := TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked inc.agreed inc.proto acked
    cases window : (sndState inc.agreed inc.proto).wnd with
    | none => rw [window] at hasWindow; cases hasWindow
    | some w =>
      have size := ((hrm.snd_sync four (by omega)).2.2.2.2.2.1 noTimeWait
        w.1 w.2.1 w.2.2 window).2.2
      unfold zeroWindowRegime adoptedZero effectiveWindow
      dsimp only
      rw [window]
      simp only [Option.map_some, Option.any_some, Option.isSome_some,
        Bool.true_and, acked, Bool.not_true, Bool.false_or, size]
      by_cases zero : r.send.window = 0#u64
      · simp [rtoZwp, rtoSyn, syn, zero]
      · have positive : r.send.window.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
        simp [rtoZwp, rtoSyn, syn, zero, positive]

#print axioms timer_resent_active_backoff

end

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickSlot

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The actual timeout preserves the row match given the previous episode's
sequence-space bound and the congestion avoidance history. -/
theorem row_matches_backoff {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg} {nm : Nat}
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i r)
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm r inc)
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row)
    (samples : RttSamplesOk inc.agreed (entries inc.log))
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (valid : inc.Ok cfgOf secret 0 tcpEndpointConfig offer handed)
    (loggedByNow : ∀ ev ∈ inc.log, ∀ t, ev.time = some t → t ≤ clk.val)
    (resent : ResentByTimerSync r inc)
    (retry : BackoffRetry (cfgOf secret) inc r clk)
    (episodeSpan : established inc.agreed inc.proto = true → r.congestion.recovery = .Fast →
      r.send.max.val + max r.send_cold.loss_flight.val 1 - (r.congestion.recover.val + 1) < 2147483648)
    (avoidanceHistory : established inc.agreed inc.proto = true →
      let es := rtoEntries inc r row.congestion clk
      rowAvoidanceHistory row (Inc.appendOwn inc (es.map Ev.entry)))
    (noWire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log) :
    let es := rtoEntries inc r row.congestion clk
    let after := Inc.appendOwn inc (es.map Ev.entry)
    after.Ok cfgOf secret 0 tcpEndpointConfig offer handed ∧ ResentByTimerSync row after ∧
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es.map (closeEv nm inc.pair)) nm row after ∧
    (RttSpec.Precision.ContainsEstimate (RttProofs.tcp r.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate) := by
  dsimp only
  obtain ⟨nativeEstimate, ⟨_, backoffRun⟩⟩ := tick_rto_shape_with_estimate _ _ _ _ slot rfl branch run
  have four := backoffRun.four_tuple
  have karn := backoffRun.effects.karn_off
  have deadline := backoffRun.effects.retry_deadline
  have rto := backoffRun.effects.rto_doubled
  have shortSyn := backoffRun.effects.short_syn_timeout
  have unaSince := backoffRun.effects.stall_origins
  have probeSince := backoffRun.effects.probe_since
  have advice := backoffRun.effects.r1_advised
  have ackTimer := backoffRun.effects.ack_deadline
  have ackOwed := backoffRun.effects.ack_owed_preserved
  have ackCause := backoffRun.effects.ack_owed_origin
  have next := backoffRun.effects.next_send
  have alive := backoffRun.effects.keep_alive_advanced
  have ecn := backoffRun.effects.ecn
  have congestionAfter := backoffRun.effects.congestion
  have loss := backoffRun.effects.loss_window
  have hostFields := backoffRun.effects.host
  have unchanged := backoffRun.effects.preserved
  have noIdleClose := branch.idle_kept
  have due := branch.retransmit_due
  have outstanding := branch.outstanding
  have noR2 := branch.r2_not_hit
  have timeoutRange := slot.slot_wf.user_timeout_ms_ok
  have idleOff := slot.slot_wf.idle_off_iff
  have live := slot.slot_wf.connected
  obtain ⟨_, issUna, unaNext, nextMax, maxBelow, flight, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, unaTime, _, _, _, _, _, _, probeTime, _⟩ := live four
  have bounds : HasFourTuple r.state → RowBounds r := fun _ =>
    ⟨issUna, unaNext.trans nextMax, (span_of_room flight)⟩
  have outstandingInLog : (earliestOutstanding inc.agreed (proj (entries inc.log))).isSome = true := by
    change (earliestOutstanding inc.agreed inc.proto).isSome = true
    rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm four issUna
      (unaNext.trans nextMax) (span_of_room flight), ite_eq_left outstanding]
    rfl
  have hasSent : r.send.iss.val < r.send.max.val := by omega
  have started : phase inc.agreed inc.proto ≠ .start := by
    rw [hrm.phase_eq]
    cases state : r.state <;> simp [rowPhase, state, hasSent, HasFourTuple] at four ⊢
  let es := rtoEntries inc r row.congestion clk
  have noTimeWait : r.state ≠ .TimeWait := fun tw => by
    have same := hrm.tw_una_max tw
    rw [same] at outstanding
    exact Nat.lt_irrefl _ outstanding
  have noSynProbe : SynNoProbeAnswered r inc := by
    intro syn
    cases answered : probesAnswered inc.agreed inc.proto
    · rfl
    · have present := (((hrm.alive_sync four).2.2.1 noTimeWait).mpr answered).2
      rw [hrm.syn_probe_unanswered four syn] at present
      cases present
  have timeoutNotExpired : userTimeoutExpiredAt inc.agreed (entries inc.log) clk.val = false := by
    by_cases answered : probesAnswered inc.agreed inc.proto = true
    · exact TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_false_of_probes_answered _ _ _ answered
    have hho_rel : TcpEffect.halfOpenPassive r = true → relistens inc.agreed inc.proto = true := by
      intro hho
      obtain ⟨hsr, hretl⟩ := (TcpEffect.halfOpenPassive_iff r).mp hho
      exact TcpLayerTopInv.relistens_of_passive_row hrm hsr noWire hretl
    have hcnt_zero : TcpEffect.halfOpenPassive r = true → r.send.una.val < r.send.max.val →
        r.retrans.retransmissions = 0#u8 →
        retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat r.send.una.val) = 0 := by
      intro _ _ hz
      have hcnt1 := retry.1
      have hst1 := retry.2.1
      have hpos : earliestRtoPosition inc.agreed (entries inc.log) = some (UInt32.ofNat r.send.una.val) := by
        have heo := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm four issUna
          (unaNext.trans nextMax) (span_of_room flight)
        rw [ite_eq_left outstanding] at heo
        change earliestOutstanding inc.agreed (proj (entries inc.log)) = _ at heo
        simp [earliestRtoPosition, heo]
      have hpa_f : probesAnswered inc.agreed (proj (entries inc.log)) = false := by
        cases hp : probesAnswered inc.agreed inc.proto
        · exact hp
        · exact absurd hp answered
      rw [retransmissionTimeouts_snoc_timeout, hpos] at hcnt1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, rtoCounts, hpa_f, Bool.and_false,
        Bool.not_false, Bool.and_true, hst1] at hcnt1
      have hu8 : U8.max = 255 := by norm_num [U8.max, UScalar.max, U8.numBits, UScalarTy.numBits]
      by_cases hfar : TcpLayerTopTimersTickRtoCond.rtoSince r = seq.FAR
      · simp only [hfar, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hcnt1
        have hexp0 : (TcpLayerTopTimersTickRto.rtoExpiryCount r).val = 0 := by
          have hfar' : (if (decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)) = true
              then r.retrans.probe_since else r.retrans.retry_since) = seq.FAR := by
            unfold TcpLayerTopTimersTickRtoCond.rtoSince TcpLayerTopTimersTickRtoCond.rtoZwp TcpLayerTopTimersTickRtoCond.rtoSyn at hfar
            simpa using hfar
          have hnotlt : ¬ (if (decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)) = true
              then r.retrans.probe_since else r.retrans.retry_since) < seq.FAR := by
            rw [hfar']; exact Nat.lt_irrefl _
          unfold TcpLayerTopTimersTickRto.rtoExpiryCount
          dsimp only
          simp only [hnotlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hz]; rfl
        rw [hexp0, hu8] at hcnt1; omega
      · simp only [hfar, ↓reduceIte, Option.isSome_some] at hcnt1
        have hexp_le : (TcpLayerTopTimersTickRto.rtoExpiryCount r).val ≤ 1 := by
          unfold TcpLayerTopTimersTickRto.rtoExpiryCount
          dsimp only
          split_ifs <;> simp [hz, core.num.U8.saturating_add_val_eq]
        rw [hu8] at hcnt1; omega
    refine TcpLayerTopTimersTickRow.userTimeoutExpiredAt_eq_false_of_not_reached clk hrm four
      noTimeWait issUna (unaNext.trans nextMax) (span_of_room flight) idleOff
      (fun on => (slot.idle_deadlines_exact.2.2.2.1 on).2)
      (fun on pending => ((hrm.retrans_sync four pending).2.1 on)) noIdleClose.1 ?_
      hho_rel hcnt_zero (fun _ _ _ => .inr (TcpEffect.resendUntil_due branch.retransmit_due))
    intro atFar configured pending hnot_ho sumAtFar
    apply noIdleClose.2.1
    have farPositive : 0 < seq.FAR.val := by
      rw [seq.FAR_val]
      decide
    have limit : r.user_timeout_ms.val < seq.FAR.val := by
      rcases timeoutRange with disabled | ⟨_, bounded⟩
      · exact absurd disabled configured
      · omega
    refine ⟨atFar, limit, four, noTimeWait, ?_, hnot_ho, pending, ?_⟩
    · intro ⟨zero, yes, _⟩
      exact answered (((hrm.alive_sync four).2.2.1 noTimeWait).mp ⟨zero, yes⟩)
    · rw [atFar]
      omega
  have values : TcpLayerTopTimersTickRtoShape.rtoProbe r = false → established inc.agreed inc.proto = true →
      row.congestion.cwnd = r.congestion.mss ∧ row.congestion.mss = r.congestion.mss ∧
      row.congestion.ssthresh.val =
        (if TcpLayerRetransmitTimeout.unaResent r then r.congestion.ssthresh.val
         else lossThresholdFor (cubicOn (entries inc.log)) (r.send.max.val - r.send.una.val)
           r.congestion.mss.val) := by
    intro openWindow _
    obtain ⟨mss, _, _, _, _, _, sizes⟩ := congestionAfter
    obtain ⟨window, threshold⟩ := sizes openWindow
    exact ⟨window, mss, hrm.settings_sync.2.1.symm ▸ threshold⟩
  have r2Syn := slot.retrans_limits_wf
  have timerFinite : r.timers.retransmit ≠ seq.FAR := by
    intro never
    rw [never] at due
    exact (Nat.lt_irrefl _ due.2)
  obtain ⟨validAfter, obligations⟩ := rto_backoff_ok row.congestion hrm four noTimeWait issUna
    outstanding (span_of_room flight) r2Syn retry.1 retry.2.1 retry.2.2.2.2 due.1 timerFinite
    timeoutNotExpired noSynProbe resent noR2 values valid loggedByNow
  have kept : ∀ o ∈ backoffKept, o.Kept deviceMtu nm l inc
      (l ++ es.map (closeEv nm inc.pair)) (es.map Ev.entry) :=
    backoff_log_kept nm l inc clk.val (rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk) started obligations
  have oldOnNewLog {f : Fld} (reads : ∀ o ∈ f.logReads, o ∈ backoffKept) :
      f.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es.map (closeEv nm inc.pair))
        nm r (Inc.appendOwn inc (es.map Ev.entry)) :=
    f.log_frame hrm bounds (fun o mem => kept o (reads o mem)) (rowMatchesInc_field hrm f)
  have resentAfter := resentByTimerSync_backoff resent (unchanged .sendUna (by decide)) loss.1
    clk.val (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto)
    (rtoR1Hit r clk) (rtoR1Report r clk)
  refine ⟨validAfter, resentAfter, ?_, estimate_containment_backoff clk nativeEstimate outstandingInLog⟩
  refine rowMatchesInc_frame hrm bounds backoffChangedParts unchanged backoffKept kept ?_
  frame_rest
  case smss_le_send_mss =>
    exact TcpLayerTopFrame.smss_le_send_mss_of_mss hrm.smss_le_send_mss (fun _ => four)
      (unchanged .agreed (by decide)) congestionAfter.1
  case tw_retransmit_clear =>
    intro timeWait
    rw [unchanged .state (by decide)] at timeWait
    exact (noTimeWait timeWait).elim
  case listen_sync =>
    exact listen_sync_backoff four (unchanged .state (by decide))
  case last_send_rto =>
    -- the expiry doubles the RTO up to its cap and sends nothing
    have ks := kept .syns (by decide)
    have kd := kept .snd (by decide)
    simp only [Obs.Kept, keptOf] at ks kd
    dsimp only [Fld.holds]
    intro _ hest y t0 r0 hout hls
    simp only [appendOwn_agreed] at hest hout
    rw [ks.2.2.2.2.2.2] at hest
    rw [kd.1] at hout
    simp only [appendOwn_agreed, appendOwn_entries, entries_map_entry, rtoEntries,
      lastSend_backoff] at hls
    simp only [appendOwn_agreed, appendOwn_entries, entries_map_entry, rtoEntries,
      rtoAfter_backoff,
      TcpLayerTopTimersTickRto.rtoAfter_snoc_timerExpired _ _ _ _ outstandingInLog]
    have old := hrm.last_send_rto four hest y t0 r0 hout hls
    obtain ⟨lo, hi⟩ := rtoAfter_range inc.agreed (entries inc.log)
    show r0 ≤ min 60000 (2 * (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto)
    exact le_min (le_trans old hi) (by linarith)
  case cong_sync =>
    intro _ establishedAfter
    have logAfter : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
      rw [appendOwn_entries, entries_map_entry]
    have protoAfter : (Inc.appendOwn inc (es.map Ev.entry)).proto =
        cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) clk.val inc.proto := by
      change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = _
      rw [logAfter]
      exact proj_backoff _ _ _ _ _ _
    have establishedBefore : established inc.agreed inc.proto = true := by
      change established inc.agreed (Inc.appendOwn inc (es.map Ev.entry)).proto = true at establishedAfter
      simpa only [protoAfter, established_cw] using establishedAfter
    obtain ⟨observed, mssLower, mssUpper, _, _, _, _, _, rtoOld, seenAck, lastAck, _⟩ :=
      hrm.cong_sync four establishedBefore
    obtain ⟨smss, dupZero, recoverPoint, recovery, _, probeSizes, _⟩ := congestionAfter
    have noFast : row.congestion.recovery ≠ .Fast := by
      rw [recovery]
      split <;> intro impossible <;> cases impossible
    have agreed : row.agreed = r.agreed := unchanged .agreed (by decide)
    have ends : row.ends = r.ends := unchanged .ends (by decide)
    have una : row.send.una = r.send.una := unchanged .sendUna (by decide)
    have rxWindow : row.has_rx_ack_window = r.has_rx_ack_window ∧
        row.last_rx_ack_window = r.last_rx_ack_window := unchanged .rxAckWindow (by decide)
    have newest := congestionNow_backoff (entries inc.log) clk.val (rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
    have dups := dupAcks_backoff inc.agreed (entries inc.log) clk.val (rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
    have recovered := inRecovery_backoff inc.agreed (entries inc.log) clk.val (rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
    have episodes := lossEpisode_backoff inc.agreed (entries inc.log) clk.val
      (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
    have episode := congrArg Prod.fst episodes
    have savedLoss := previous_loss_backoff (clk := clk) hrm four establishedBefore hasSent maxBelow (span_of_room flight)
      una loss (episodeSpan establishedBefore)
      (fun fast => saved_flight_from_log hrm valid four establishedBefore fast)
    have receives : rxs (Inc.appendOwn inc (es.map Ev.entry)).proto = rxs inc.proto := by
      rw [protoAfter, rxs_cw]
    have repairHistory : rowRepairHistory row (Inc.appendOwn inc (es.map Ev.entry)) :=
      rowRepairHistory_after_timer (entries inc.log)
        (TcpLayerTopTimersTickRtoRmiLog.backoffRest clk.val (rtoCong inc r row.congestion)
          (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)) clk.val
        (by rw [logAfter]; exact congrArg _ (TcpLayerTopTimersTickRtoRmiLog.rtoBackoffEntries_eq _ _ _ _ _))
        (fun e he x m h => by
          subst h
          rcases TcpLayerTopTimersTickRtoRmiLog.restKind_of_mem he with ⟨_, h⟩ | h | h | h <;> cases h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨savedLoss, avoidanceHistory establishedBefore, repairHistory⟩⟩
    · rw [logAfter]
      change ∃ c, congestionNow (entries inc.log ++
        rtoBackoffEntries clk.val (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto)
          (rtoR1Hit r clk) (rtoR1Report r clk)) = some c ∧ _
      rw [newest]
      cases probe : TcpLayerTopTimersTickRtoShape.rtoProbe r with
      | false =>
        exact ⟨⟨row.congestion.cwnd.val, row.congestion.ssthresh.val, row.congestion.mss.val⟩,
          by simp [rtoCong, probe, establishedBefore], rfl, rfl, rfl⟩
      | true =>
        obtain ⟨window, threshold⟩ := probeSizes probe
        rw [window, threshold, smss]
        simpa [rtoCong, probe] using observed
    · simpa only [agreed, smss] using mssLower
    · rw [agreed, ends, smss, appendOwn_agreed]
      exact mssUpper
    · rw [logAfter, dupZero]
      simp [es, rtoEntries, dups]
    · intro _
      rw [logAfter, dupZero]
      simp [es, rtoEntries, dups]
    · rw [logAfter]
      simp [es, rtoEntries, noFast, recovered, episode]
    · rw [logAfter]
      simp [es, rtoEntries, recovered]
    · rw [logAfter]
      intro ep existsEpisode
      change (lossEpisode inc.agreed (entries inc.log ++ es)).1 = some ep at existsEpisode
      have absent : (lossEpisode inc.agreed (entries inc.log ++ es)).1 = none := episode
      rw [absent] at existsEpisode
      cases existsEpisode
    · refine ⟨fun _ => by rw [una, recoverPoint]; omega, fun rp point => ?_⟩
      -- the timeout raises the recovery point to SND.NXT, where the runtime puts `recover + 1`
      have maxRow : row.send.max = r.send.max := unchanged .sendMax (by decide)
      have nxt := (hrm.snd_sync four hasSent).2.2.1
      rw [logAfter] at point
      change rtoRecoveryPoint inc.agreed (entries inc.log ++ rtoBackoffEntries clk.val
        (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk)
        (rtoR1Report r clk)) = some rp at point
      rw [TcpLayerTopTimersTickRtoRmiLog.rtoRecoveryPoint_backoff] at point
      simp only [outstandingInLog, ↓reduceIte] at point
      change (match rtoRecoveryPoint inc.agreed (entries inc.log) with
        | none => some (sndState inc.agreed inc.proto).nxt
        | some rp => some (if lt32 rp (sndState inc.agreed inc.proto).nxt then
            (sndState inc.agreed inc.proto).nxt else rp)) = some rp at point
      rw [nxt] at point
      have recoverMax : row.congestion.recover.val + 1 = r.send.max.val := by
        rw [recoverPoint]; omega
      rw [maxRow, recoverMax]
      refine ⟨?_, Nat.le_refl _⟩
      cases old : rtoRecoveryPoint inc.agreed (entries inc.log) with
      | none =>
        rw [old] at point
        exact (Option.some.inj point).symm
      | some rp0 =>
        rw [old] at point
        obtain ⟨atOld, belowMax⟩ := rtoOld.2 rp0 old
        have unaBelow : r.send.una.val ≤ r.congestion.recover.val + 1 :=
          rtoOld.1 (by rw [old]; simp)
        have pointEq := (Option.some.inj point).symm
        rw [pointEq]
        split
        · rfl
        · rename_i notBelow
          rw [atOld]
          rcases Nat.lt_or_eq_of_le belowMax with lt | eq
          · exfalso
            apply notBelow
            rw [atOld]
            exact lt32_ofNat_of_lt _ _ lt (by omega)
          · rw [eq]
    · rw [rxWindow.1, receives]
      exact seenAck
    · rw [rxWindow.2, receives]
      exact lastAck
  case cubic_sync =>
    intro _ _ active
    obtain ⟨cubic, probe⟩ := hostFields.cubic_probe active
      (fun prior => (hrm.cubic_sync four noTimeWait prior).2.1)
    have zwpTrue : rtoZwp r = true := ((Bool.and_eq_true _ _).mp probe).1
    have oldActive := (congrArg congestion.Cubic.epoch_active cubic).symm.trans active
    obtain ⟨establishedBefore, algorithm, _, sentData, estimate, remainder, count⟩ :=
      hrm.cubic_sync four noTimeWait oldActive
    have sizes := congestionAfter.2.2.2.2.2.1 probe
    have recovery := congestionAfter.2.2.2.1
    change row.congestion.recovery = (if rtoZwp r then .None else .Timeout) at recovery
    rw [zwpTrue] at recovery
    have phase := timer_resent_active_backoff hrm four noTimeWait issUna outstanding (span_of_room flight)
      congestionAfter clk 0
    unfold rtoEntries at phase
    rw [timerResentActive_backoff] at phase
    change ((earliestOutstanding inc.agreed inc.proto).isSome &&
      !zeroWindowRegime inc.agreed inc.proto) =
      (match row.congestion.recovery with | .Timeout => true | _ => false) at phase
    rw [recovery] at phase
    have quiet : ((earliestOutstanding inc.agreed (proj (entries inc.log))).isSome &&
        !zeroWindowRegime inc.agreed (proj (entries inc.log))) = false := phase
    have logAfter : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
      rw [appendOwn_entries, entries_map_entry]
    have bare : es = rtoBackoffEntries clk.val none false (rtoR1Hit r clk) (rtoR1Report r clk) := by
      simp [es, rtoEntries, rtoCong, probe]
    have boundAfter : cubicCaBounds inc.agreed (entries inc.log ++ es) =
        cubicCaBounds inc.agreed (entries inc.log) := by
      rw [bare]
      exact TcpLayerTopTimersTickRtoRmiLog.cubicCaBounds_quiet_backoff _ _ _ _ _ quiet
    have protoAfter : (Inc.appendOwn inc (es.map Ev.entry)).proto = inc.proto := by
      change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = proj (entries inc.log)
      rw [logAfter]
      simpa [es, rtoEntries, probe, cwOpt] using
        (proj_backoff (entries inc.log) clk.val (rtoCong inc r row.congestion)
          (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk))
    have settings : row.settings.algorithm = r.settings.algorithm := unchanged .ccAlgorithm (by decide)
    have iss : row.send.iss = r.send.iss := unchanged .sendIss (by decide)
    have una : row.send.una = r.send.una := unchanged .sendUna (by decide)
    refine ⟨?_, settings.trans algorithm, CongestionBackoff.not_fast congestionAfter, ?_, ?_, ?_, ?_⟩
    · change established (Inc.appendOwn inc (es.map Ev.entry)).agreed
        (Inc.appendOwn inc (es.map Ev.entry)).proto = true
      simpa only [appendOwn_agreed, protoAfter] using establishedBefore
    · simpa only [iss, una] using sentData
    · change row.cc.cubic.w_est.val ≤ max
        (cubicCaBounds (Inc.appendOwn inc (es.map Ev.entry)).agreed
          (entries (Inc.appendOwn inc (es.map Ev.entry)).log)).2 row.congestion.cwnd.val
      simpa only [appendOwn_agreed, logAfter, boundAfter, cubic, sizes.1] using estimate
    · simpa only [cubic, sizes.1] using remainder
    · simpa only [cubic, sizes.1] using count
  case ecn_sync =>
    change row.ecn.ece_owed = r.ecn.ece_owed ∧ row.ecn.timer_hold = false ∧
      row.ecn.cwr_owed = (if TcpLayerTopTimersTickRtoShape.rtoProbe r then r.ecn.cwr_owed else
        match r.agreed.ecn with | .Off => r.ecn.cwr_owed | .On => true) ∧
      row.ecn.reduced_until =
        (if TcpLayerTopTimersTickRtoShape.rtoProbe r then r.ecn.reduced_until else r.send.max) at ecn
    obtain ⟨echo, hold, cwr, toRed⟩ := ecn
    have unaKept : row.send.una = r.send.una := unchanged .sendUna (by decide)
    have issKept : row.send.iss = r.send.iss := unchanged .sendIss (by decide)
    have maxKept : row.send.max = r.send.max := unchanged .sendMax (by decide)
    have finKept : row.send.fin = r.send.fin := unchanged .sendFin (by decide)
    -- Outside a probe-only expiry, `reduced_until` reaches SND.MAX, passing data end and ISS.
    have cover : TcpLayerTopTimersTickRtoShape.rtoProbe r = false →
        max (TcpLayerTier1.eceDataEnd row.send).val (row.send.iss.val + 1) ≤
          row.ecn.reduced_until.val := by
      intro hnp
      have hde := TcpLayerTier1.eceDataEnd_le_max row.send
      have hm : row.send.max.val = r.send.max.val := congrArg UScalar.val maxKept
      have hi : row.send.iss.val = r.send.iss.val := congrArg UScalar.val issKept
      have hr : row.ecn.reduced_until.val = r.send.max.val := by
        simpa [hnp] using congrArg UScalar.val toRed
      refine Nat.max_le.mpr ⟨?_, ?_⟩ <;> omega
    have probeLog : TcpLayerTopTimersTickRtoShape.rtoProbe r = true →
        onlyZeroWindowProbeOutstanding inc.agreed (proj (entries inc.log)) = true ∧
        rtoCong inc r row.congestion = none := fun hp =>
      ⟨TcpLayerTopStreamProbeRto.onlyZeroWindowProbe_of_rtoProbe hrm four noTimeWait
          issUna outstanding hp,
        by simp [rtoCong, hp]⟩
    have notProbeLog : TcpLayerTopTimersTickRtoShape.rtoProbe r = false →
        onlyZeroWindowProbeOutstanding inc.agreed (proj (entries inc.log)) = false := fun hnp =>
      TcpLayerTopStreamProbeRto.not_onlyZeroWindowProbe_of_rtoProbe_false hrm four noTimeWait
        issUna outstanding (by have := span_of_room flight; omega) hnp
    refine ecn_sync_backoff hrm (unchanged .state (by decide)) (unchanged .agreed (by decide))
      echo ?_ ?_ ?_ hold toRed unaKept maxKept issKept finKept cover
      clk.val (rtoCong inc r row.congestion)
      (rtoR1Hit r clk) (rtoR1Report r clk) probeLog notProbeLog
    · intro before
      rw [cwr]
      cases zwp : TcpLayerTopTimersTickRtoShape.rtoProbe r <;> cases ec : r.agreed.ecn <;> simp [zwp, ec, before]
    · intro zero
      simpa only [zero, ↓reduceIte] using cwr
    · intro openWindow on
      simpa only [openWindow, on, Bool.false_eq_true, ↓reduceIte] using cwr
  case owed_sync =>
    refine owed_sync_backoff unchanged issUna unaNext ackOwed next outstanding (oldOnNewLog ?_)
    intro o mem
    simp [Fld.logReads] at mem
    subst o
    decide
  case alive_sync =>
    refine alive_sync_backoff unchanged outstanding alive hostFields.last_keep_alive_eq (oldOnNewLog ?_)
    intro o mem
    simp [Fld.logReads] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  case ack_allowance_sync =>
    refine ack_allowance_sync_backoff hrm unchanged ackCause (oldOnNewLog ?_)
    intro o mem
    simp [Fld.logReads] at mem
    rcases mem with rfl | rfl <;> decide
  case ack_owed_read =>
    have allow : Fld.ack_allowance_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ es.map (closeEv nm inc.pair)) nm r (Inc.appendOwn inc (es.map Ev.entry)) := by
      refine oldOnNewLog ?_
      intro o mem
      simp [Fld.logReads] at mem
      rcases mem with rfl | rfl <;> decide
    have before : Fld.ack_owed_read.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ es.map (closeEv nm inc.pair)) nm r (Inc.appendOwn inc (es.map Ev.entry)) := by
      refine Fld.ack_owed_read.log_frame hrm bounds (fun o mem => ?_) (rowMatchesInc_field hrm _)
      simp only [Fld.logReads, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact kept _ (by decide)
      · exact kept _ (by decide)
      · refine Obs.ackSince_kept ?_
        rw [entries_map_entry]
        exact TcpLayerTopTimersRtoRfc.rtoBackoffEntries_noAckSend _ _ _ _ _
    exact ack_owed_read_backoff hrm unchanged ackCause allow before
  case ack_timer_unacked =>
    exact ack_timer_unacked_backoff hrm (unchanged .state (by decide))
      (unchanged .recvUnack (by decide)) ackTimer
  case retrans_sync =>
    exact retrans_sync_backoff hrm bounds unchanged noTimeWait r2Syn retry.1 noSynProbe unaSince.1
      probeSince advice row.congestion
  case rto_sync =>
    exact rto_sync_backoff hrm (unchanged .state (by decide)) bounds hasSent outstandingInLog samples
      rto shortSyn retry.2.2.1 retry.2.2.2.1 clk.val (rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
  case retrans_timer_ge_lastSend =>
    exact retrans_timer_ge_lastSend_backoff hrm unchanged due.1 due.2 deadline clk.val
      (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
  case karn_sync =>
    exact karn_sync_backoff clk.val (rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk) karn
  case stream_closed =>
    show StreamClosed deviceMtu (network (Inc.appendOwn inc (es.map Ev.entry)).pair) inc.agreed
      (entries (Inc.appendOwn inc (es.map Ev.entry)).log)
    rw [appendOwn_entries, entries_map_entry, appendOwn_pair]
    -- an expiry the closures count takes no persist-probe exemption, so its cut to one SMSS
    -- and its CWR record are in its own entries
    have noProbe : onlyZeroWindowProbeOutstanding inc.agreed (proj (entries inc.log)) = false →
        TcpLayerTopTimersTickRtoShape.rtoProbe r = false := fun hz =>
      TcpLayerTopStreamClosedTim.rtoProbe_false hrm four noTimeWait issUna outstanding hz
    refine hrm.stream_closed.backoff ?_ ?_ ?_
    · intro hsome hect
      unfold rtoCong at hsome
      split at hsome
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        simp only [hc.1, Bool.true_and]
        exact hect
      · cases hsome
    · intro hest _ _ hz
      have hp := noProbe hz
      have hest' : established inc.agreed inc.proto = true := hest
      obtain ⟨hcw, hmss, hss⟩ := values hp hest'
      refine ⟨⟨row.congestion.cwnd.val, row.congestion.ssthresh.val, row.congestion.mss.val⟩,
        ?_, ?_, ?_⟩
      · unfold rtoCong
        rw [ite_eq_left (by rw [hp, hest']; rfl)]
      · show row.congestion.cwnd.val ≤ row.congestion.mss.val
        rw [hcw, hmss]
      · intro hnr
        rw [resent hest'] at hnr
        show row.congestion.ssthresh.val ≤ lossThresholdFor (cubicOn (entries inc.log))
          (flightSize inc.agreed inc.proto) row.congestion.mss.val
        rw [flightSize_of_row hrm four issUna outstanding (span_of_room flight), hmss, hss,
          ite_eq_right (Bool.eq_false_iff.mp hnr)]
    · intro _ hect _ hz
      show (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) = true
      rw [noProbe hz]
      exact hect
  case invalid_ack_sync =>
    intro _ rb k
    have protoAfter : (Inc.appendOwn inc (es.map Ev.entry)).proto =
        cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) clk.val inc.proto := by
      change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = _
      rw [appendOwn_entries, entries_map_entry]
      exact proj_backoff (entries inc.log) clk.val (rtoCong inc r row.congestion)
        (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
    have invKept : row.incarnation.recv_cold.invalid_ack_at = r.incarnation.recv_cold.invalid_ack_at :=
      unchanged .recvColdInvalidAck (by decide)
    rw [appendOwn_agreed, protoAfter, invKept]
    cases (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto)
    · exact hrm.invalid_ack_sync four rb k
    · change match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed
          (inc.proto ++ [.cwndReduced clk.val]) with
        | none => r.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => r.incarnation.recv_cold.invalid_ack_at.val = t
      rw [TcpProtoSpec.invalidAckAt_snoc_nonReceived _ _ _ _ (by intro _ h; cases h)]
      exact hrm.invalid_ack_sync four rb k

/-- The actual arrival tick preserves the host relation on a live timeout.
The same prefix carries the resend marks, and the expiry rewinds the cursor. -/
theorem tick_row_out_backoff {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {init : List (Inc Msg)} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (dueBefore : DueInv deviceMtu mem laws s cs l)
    (present : SlotSome mem s i r)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some r, back))
    (last : cs (slotRecordId i r) = init ++ [inc])
    (branch : TickRtoBackoff r s.clock) (counted : r.send.una ≠ r.send.iss → r.retrans.retry_since ≠ seq.FAR)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock = ok row)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s'))
    (range : TimerResentRange r inc)
    (retry : BackoffRetry (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc r s.clock) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h i r s.clock closed s' ∧
    TickBackoffOut laws config key cookieKey deviceMtu s s' cs l h i r row inc := by
  let nm := slotRecordId i r
  let es := rtoEntries inc r row.congestion s.clock
  let evs := es.map (closeEv nm inc.pair)
  let tags := es.map (TcpLayerTopTimersTickReads.tickTag inc.pair)
  let after := Inc.appendOwn inc (es.map Ev.entry)
  let records := TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry)
  let installed : Tcp M Bf Rn Rw Ow :=
    TcpLayerTickRowForTake.raiseFlags row { s with rows := back (some row) }
  have slot := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  obtain ⟨_, backoffRun⟩ := tick_rto_shape _ _ _ _ slot rfl branch run
  have four := backoffRun.four_tuple
  have congestion := backoffRun.effects.congestion
  have loss := backoffRun.effects.loss_window
  have fields := backoffRun.effects.host
  have kept := backoffRun.effects.preserved
  have state : row.state = r.state := kept .state (by decide)
  have live := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four
  have latest : (cs nm).getLast? = some inc := by rw [last]; simp
  have matched := TcpLayerTopTimersTickNow.rmi_last_of_slot (inc := inc) slot live latest
  have wf := slot.slot_wf.connected
  obtain ⟨_, issUna, _, _, _, flight, _⟩ := wf four
  have resent := resent_by_timer_of_range matched four issUna branch.outstanding (span_of_room flight) range
  have afterRange : TimerResentRange row after :=
    timer_resent_range_backoff range (kept .sendUna (by decide)) (kept .sendMax (by decide))
      loss.1 s.clock.val (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto)
      (rtoR1Hit r s.clock) (rtoR1Report r s.clock)
  have named : nm ∈ names (toHostLog l) := matched.in_names
  have member : inc ∈ cs nm := by rw [last]; simp
  have valid : inc.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) :=
    (reads.1 nm named).2.2.2.2.2.2.2.2 inc member
  have samples : RttSamplesOk inc.agreed (entries inc.log) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sampleRule, _⟩ := valid
    exact sampleRule
  have oldTimes := rel.clock_inv.host_time_le
  have timed := TcpLayerTopTimersTickShared.ev_time_le_of_recReads (reads.1 nm named)
    (fun ev found ta eq => oldTimes _ (TcpLayerTopRecoverable.mem_subLog found) ta eq)
    inc member
  have episodeSpan : established inc.agreed inc.proto = true → r.congestion.recovery = .Fast →
      r.send.max.val + max r.send_cold.loss_flight.val 1 - (r.congestion.recover.val + 1) < 2147483648 := by
    intro opened fast
    exact TcpLayerTopDataCong.episode_span_of_saved_flight matched four opened (span_of_room flight)
      (saved_flight_from_log matched valid four opened fast) fast
  have historyAfter : established inc.agreed inc.proto = true → rowAvoidanceHistory row after := by
    intro opened
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, prior⟩ := matched.cong_sync four opened
    exact rowAvoidanceHistory_backoff r row inc s.clock.val (rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r s.clock) (rtoR1Report r s.clock)
      prior.2.1 (kept .sendUna (by decide)) (kept .sendMax (by decide)) congestion.2.2.2.2.1
  obtain ⟨validAfter, _, matchAfter, containsAfter⟩ :=
    row_matches_backoff slot matched branch run samples valid timed resent retry episodeSpan
      historyAfter (TcpLayerTopNoWireClose.no_wire_close_of_hostReads reads rel.only_logged matched.in_names member)
  have hostRead : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) records (tcpCookieTags cookieKey) := host_reads_backoff reads named last oldTimes matched.not_ended rows.handOffs_complete validAfter
  have due : (r.timers.wake.val ≤ s.clock.val ∧ r.timers.wake.val < seq.FAR.val) ∨
      (s.clock = seq.FAR ∧ r.incarnation.tw_at_far = true) := Or.inl branch.wake_due
  have actual : TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
    simp only [TcpLayerTickRowForTake.TickRun, due, ↓reduceIte]
    rw [TcpLayerTopTimersTickHost.output_tick_bumped]
    exact run
  have liveResult : TcpLayerTickRowForTake.stateClosed r.state = false := by
    cases answer : TcpLayerTickRowForTake.stateClosed r.state
    · rfl
    · exact (live ((TcpLayerTopTimersTickRelOut.stateClosed_iff _).mp answer)).elim
  have selectedTick : Tcp.tick_row_for_take mem s i s.clock = ok (false, installed) := by
    rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s i s.clock r row back read actual,
      show row.incarnation.state = _ from state]
    simp only [Bool.false_eq_true, ↓reduceIte, liveResult, installed]
  obtain ⟨_, _, _, reportFlags, adviceFlags, step⟩ :=
    slot_step_backoff slot present read last branch run selectedTick
  have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row) read
  have goodSlot := slot_inv_backoff slot branch counted run reportFlags adviceFlags step matchAfter
  have logEq : after.proto = cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) s.clock.val inc.proto := by
    change proj (entries (Inc.appendOwn inc ((rtoEntries inc r row.congestion s.clock).map Ev.entry)).log) = _
    rw [appendOwn_entries, entries_map_entry, rtoEntries, proj_backoff]
    rfl
  obtain ⟨_, _, _, pending, _⟩ := rel.host_queue.pending_reports_match
  obtain ⟨pendingAfter, reportsAfter⟩ := backoff_reports fields (pending i r present)
  have facts : ∀ e ∈ es,
      let x := closeEv nm inc.pair e
      let tag := TcpLayerTopTimersTickReads.tickTag inc.pair e
      x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s.clock.val ∧
      tag.ev.isOpen = false ∧ tag.ev.time = some s.clock.val ∧ ∀ owed, owedStep owed x = some owed := by
    intro e found
    change e ∈ rtoEntries inc r row.congestion s.clock at found
    rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have quiet : ∀ x ∈ evs,
      x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s.clock.val ∧
      ∀ owed, owedStep owed x = some owed := by
    intro x found
    obtain ⟨entry, member, rfl⟩ := (List.mem_map (f := closeEv nm inc.pair)).1 found
    obtain ⟨a, b, c, d, time, _, _, owed⟩ := facts entry member
    exact ⟨a, b, c, d, time, owed⟩
  have tagQuiet : ∀ x ∈ tags, x.ev.isOpen = false ∧ x.ev.time = some s.clock.val := by
    intro x found
    obtain ⟨entry, member, rfl⟩ :=
      (List.mem_map (f := TcpLayerTopTimersTickReads.tickTag inc.pair)).1 found
    obtain ⟨_, _, _, _, _, openCall, time, _⟩ := facts entry member
    exact ⟨openCall, time⟩
  have framed : TcpTopRel mem laws config key cookieKey deviceMtu installed (l ++ evs) h ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu installed cs' (l ++ evs) ∧
        NotBeforeInv deviceMtu mem laws installed cs' (l ++ evs) ∧
        DueInv deviceMtu mem laws installed cs' (l ++ evs) ∧
        (∀ n, n ≠ slotRecordId i r → cs' n = cs n) ∧ cs' = records := by
    refine TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (xs := tags)
      (timer := TcpLayerTopTimersTickRtoRmiLog.backoff_timer four)
      (quiet := fun e he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact TcpLayerTopTimersTickCloseLog.closeEv_sizeQuiet _ _ _)
      (receiveQuiet := fun e he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact TcpLayerTopTimersTickCloseLog.closeEv_receiveQuiet _ _ _)
      (recordsFit := fun cs' => cs' = records)
      (stillReopen := fun _ => fields.reopen_eq)
      (ordinary := TcpLayerTopTimersTickCloseLog.closeEvs_no_handoff TcpLayerTopTimersTickRtoRmiLog.backoff_no_handoff)
      (way := TcpLayerTopTimersTickCloseLog.closeEvs_oneWay TcpLayerTopTimersTickRtoRmiLog.backoff_oneWay)
      (hdtw := fun _ _ _ _ le => ⟨fun _ => le.trans_lt (backoffRun.effects.later rel.clock_inv.clock_lt_far),
        .of_ne (by
        rw [state]; intro htw
        exact (Nat.ne_of_lt branch.retransmit_due.2)
          (congrArg UScalar.val (matched.tw_retransmit_clear htw)))⟩)
      rel present update
      TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
      fields.generation_eq (kept .ends (by decide)) (kept .bound (by decide)) (Or.inl fields.reset_eq)
      live (Or.inl state) (fun _ bit => ⟨live, fields.deferred_of bit⟩)
      (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair es)
      (TcpLayerTopTimersTickCloseLog.closeEvs_only_logged (by
        intro e found
        rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl))
      (fun x found => (tagQuiet x found).1) (fun x found => (tagQuiet x found).2)
      (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent rel.kept (fun x found => by obtain ⟨a, b, c, d, _⟩ := quiet x found; exact ⟨a, b, c, d⟩))
      (fun x found => (quiet x found).2.2.2.2.1)
      (fun _ owed x found => (quiet x found).2.2.2.2.2 owed)
      reportsAfter pendingAfter reads rows notBefore dueBefore ?_
    · intro _
      refine ⟨records, after, hostRead, step.cs'_other, ?_, ?_, ?_, ?_, goodSlot,
        (fun impossible _ => (live (state.symm.trans impossible)).elim), (fun _ => matchAfter), rfl⟩
      · exact ⟨_, _, step.cs_nm, step.cs'_nm, step.start_eq, step.pair_eq,
          step.carried_eq, step.agreed_eq⟩
      · exact rows.reopen_no_syn_data nm named inc member
      · intro listening
        have ended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen after.toConn listening
        change TcpProtoSpec.ended after.proto = true at ended
        rw [logEq, ended_cw, matched.not_ended] at ended
        cases ended
      · rw [logEq, crossingSyns_cw, ourSyns_cw]
        exact rows.all_syns_ws nm named inc member
  have installedEq : s' = installed :=
    congrArg Prod.snd (TcpLayerScoreboard.ok_inj (tick.symm.trans selectedTick))
  have atClock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val evs :=
    TcpLayerTopTimersTickShared.at_of_time_list _ (fun x found => (quiet x found).2.2.2.2.1)
  have own : ∀ e ∈ evs, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e :=
    fun x found => ⟨(quiet x found).1, (quiet x found).2.1⟩
  have rowOut := TcpLayerTopTimersTickRelOut.tick_row_out_of_due present read due actual (Or.inl state)
    ⟨evs, framed.1, atClock, own⟩ tick
  obtain ⟨chosen, postReads, postRows, postNotBefore, postDue, otherRecords, same⟩ := framed.2
  subst chosen
  have timed : Machines.Calls.OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l evs s.clock.val s.clock.val :=
    (TcpLayerTopTimersTickRtoRmiLog.onTime_backoff_of_step rel reads rows framed.1
      postReads postRows step update.clock live state logEq atClock own
      (fun _ found t feedback same => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
        cases x <;> simp [TcpLayerTopTimersTickCloseLog.closeEv] at same)).2.2
  refine ⟨rowOut, afterRange, timer_resend_cursor_backoff slot branch run, containsAfter,
    ?_, ?_, atClock, own, ?_, timed, ?_⟩
  · rw [installedEq]
    exact TcpLayerTopFrameHost.slot_at step
  · simpa only [installedEq] using framed.1
  · rw [installedEq]
    exact TcpLayerTopTimersTickRelOut.tickFrame_of_slotUpdate update rfl rfl
  · rw [installedEq]
    exact ⟨records, postReads, postRows, postNotBefore, postDue, otherRecords⟩

end

#print axioms row_matches_backoff
#print axioms tick_row_out_backoff
end TcpLayerTopTimersTickRtoOk
