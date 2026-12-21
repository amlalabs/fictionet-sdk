import FictionetLayerTcp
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
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Return.Ended
import TcpLayer.Lemmas.Timers.Tick.Return.Events
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickReads (extendMany extendMany_log)
open TcpLayerTopTimersTickRto (rtoExpiryCount)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoOk

open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv toHostLog_closeEvs)
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The backed-off estimator follows the RFC fold at the expiry, using the
earlier samples to determine whether an unacknowledged SYN had a short RTO. -/
theorem rto_sync_backoff {row : conn.Conn Bf Rn}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc) (state : Part.state.Same r row)
    (bounds : HasFourTuple r.state → RowBounds r)
    (hasSent : r.send.iss.val < r.send.max.val)
    (outstanding : (earliestOutstanding inc.agreed (proj (entries inc.log))).isSome = true)
    (samples : RttSamplesOk inc.agreed (entries inc.log))
    (deadline : row.rtt.rto.val = min 60000 (2 * r.rtt.rto.val))
    (syn : row.rtt.short_syn_timeout =
      (r.rtt.short_syn_timeout || decide (r.send.una = r.send.iss)))
    (originSyn : (deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn) = true →
      r.send.una = r.send.iss)
    (deferredSyn : r.send.una = r.send.iss → ∀ pre, pre <+: entries inc.log →
      earliestOutstanding inc.agreed (proj pre) = none →
      ∀ origin, deferredRtoOrigin inc.agreed pre = some origin → origin.syn = true)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    Fld.rto_sync.holds deviceMtu lwB lwE l nm row
      (Inc.appendOwn inc ((rtoBackoffEntries t cong cr na rep).map Ev.entry)) := by
  have sameState : row.state = r.state := state
  simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
    rtoAfter_backoff, sameState]
  intro four
  obtain ⟨issUna, _, _⟩ := bounds four
  obtain ⟨iss, _, _, acked, _⟩ := hrm.snd_sync four hasSent
  have awaiting : decide (r.send.una = r.send.iss) =
      awaitingSynAck inc.agreed (proj (entries inc.log)) := by
    change _ = ((sndState inc.agreed inc.proto).iss.isSome &&
      !(sndState inc.agreed inc.proto).synAcked)
    rw [iss, acked]
    by_cases same : r.send.una = r.send.iss
    · simp [same]
    · have advances : r.send.iss.val < r.send.una.val := by
        have different : r.send.una.val ≠ r.send.iss.val := fun eq =>
          same (UScalar.eq_of_val_eq eq)
        omega
      simp [same, advances]
  have waiting : decide (r.send.una = r.send.iss) =
      (awaitingSynAck inc.agreed (proj (entries inc.log)) ||
        (deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn)) := by
    rw [← awaiting]
    cases origin : (deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn)
    · simp
    · simp [originSyn origin]
  have short : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).shortSyn = true ∨
      (awaitingSynAck inc.agreed (proj (entries inc.log)) ||
        (deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn)) = false ∨
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto < 3000 := by
    by_cases isSyn : r.send.una = r.send.iss
    · rcases TcpLayerTopTimersTickRto.rtoAfter_short_syn_condition tcpEndpointConfig.rto inc.agreed
        (entries inc.log) (by decide) samples (deferredSyn isSyn) with shortSyn | notWaiting | below
      · exact Or.inl shortSyn
      · rw [← awaiting] at notWaiting
        simp [isSyn] at notWaiting
      · exact Or.inr (Or.inr below)
    · refine Or.inr (Or.inl ?_)
      rw [← waiting]
      simp [isSyn]
  exact TcpLayerTopTimersTickRto.rtt_expire_preserves_rto_sync inc.agreed (entries inc.log)
    t r.rtt row.rtt (decide (r.send.una = r.send.iss)) outstanding waiting
    (hrm.rto_sync four).1 (hrm.rto_sync four).2 deadline syn short

/-- The timeout clears pacing and records a congestion signal on an
ECN-marked connection when the window is open. -/
theorem ecn_sync_backoff {row : conn.Conn Bf Rn}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (state : Part.state.Same r row) (agreed : Part.agreed.Same r row)
    (echo : row.ecn.ece_owed = r.ecn.ece_owed)
    (keepsCwr : r.ecn.cwr_owed = true → row.ecn.cwr_owed = true)
    (zeroWindow : TcpLayerTopTimersTickRtoShape.rtoProbe r = true → row.ecn.cwr_owed = r.ecn.cwr_owed)
    (openWindow : TcpLayerTopTimersTickRtoShape.rtoProbe r = false → r.agreed.ecn = .On → row.ecn.cwr_owed = true)
    (_hold : row.ecn.timer_hold = false)
    (reduced : row.ecn.reduced_until =
      if TcpLayerTopTimersTickRtoShape.rtoProbe r then r.ecn.reduced_until else r.send.max)
    (unaKept : row.send.una = r.send.una) (maxKept : row.send.max = r.send.max)
    (issKept : row.send.iss = r.send.iss) (finKept : row.send.fin = r.send.fin)
    (cover : TcpLayerTopTimersTickRtoShape.rtoProbe r = false →
      max (TcpLayerTier1.eceDataEnd row.send).val (row.send.iss.val + 1) ≤
        row.ecn.reduced_until.val)
    (t : Nat) (cong : Option CongestionVars) (na rep : Bool)
    (probeLog : TcpLayerTopTimersTickRtoShape.rtoProbe r = true →
      onlyZeroWindowProbeOutstanding inc.agreed (proj (entries inc.log)) = true ∧ cong = none)
    (notProbeLog : TcpLayerTopTimersTickRtoShape.rtoProbe r = false →
      onlyZeroWindowProbeOutstanding inc.agreed (proj (entries inc.log)) = false) :
    let cr := !TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto
    Fld.ecn_sync.holds deviceMtu lwB lwE l nm row
      (Inc.appendOwn inc ((rtoBackoffEntries t cong cr na rep).map Ev.entry)) := by
  dsimp only
  set cr := !TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto
  set es : List (Entry Msg) := rtoBackoffEntries t cong cr na rep with esDef
  have hentries : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  have hproto : (Inc.appendOwn inc (es.map Ev.entry)).proto = cwOpt cr t inc.proto := by
    change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = _
    rw [hentries]
    exact proj_backoff (entries inc.log) t cong cr na rep
  have sameState : row.state = r.state := state
  have sameAgreed : row.agreed = r.agreed := agreed
  have hdeKept : TcpLayerTier1.eceDataEnd row.send = TcpLayerTier1.eceDataEnd r.send := by
    unfold TcpLayerTier1.eceDataEnd
    rw [maxKept, finKept]
  simp only [Fld.holds, appendOwn_agreed, hentries, hproto, ectEver_cw, ecnMayMark_cw,
    ecnRequired_cw, peerSyn_cw, eceOn_cw, sameState, sameAgreed, echo]
  intro four
  obtain ⟨seen, marks, required, owed, pending, request, rtwOld, _, winOld, ruOld, guardOld⟩ :=
    hrm.ecn_sync four
  have ruNew : row.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling row.send := by
    rw [TcpLayerTier1.ecnReductionCeiling_congr issKept maxKept, reduced]
    split
    · exact ruOld
    · exact Nat.le_max_left _ _
  have hlastRed : TcpLayerTopTimersTickRtoShape.rtoProbe r = false →
      lastReductionOffset inc.agreed (entries inc.log ++ es) =
        some (sentNew inc.agreed (entries inc.log)) := fun hnp =>
    TcpLayerTopTimersTickRtoRmiLog.lastReductionOffset_backoff _ _ _ _ _ _ _ (notProbeLog hnp)
  have hrtwCut : TcpLayerTopTimersTickRtoShape.rtoProbe r = false →
      reducedThisWindow inc.agreed (entries inc.log ++ es) = true := by
    intro hnp
    unfold reducedThisWindow
    rw [hlastRed hnp, TcpLayerTopTimersTickRtoRmiLog.sentNew_backoff]
    simp
  refine ⟨seen, marks, required, owed, ?_, ?_, ?_, ?_, ?_⟩
  · intro after
    cases sent : cr with
    | false =>
      rw [sent, cwrPending_cw_false] at after
      exact keepsCwr (pending after)
    | true =>
      have h : (!TcpLayerTopTimersTickRtoShape.rtoProbe r) = true ∧ ectEver inc.proto = true := by
        simpa only [cr, Bool.and_eq_true] using sent
      exact openWindow (by simpa using h.1) (seen h.2)
  · intro after marked
    cases sent : cr with
    | false =>
      have zero : TcpLayerTopTimersTickRtoShape.rtoProbe r = true := by
        cases h : TcpLayerTopTimersTickRtoShape.rtoProbe r <;> simp [cr, h, marked] at sent ⊢
      rw [zeroWindow zero] at after
      rw [cwrPending_cw_false]
      exact request after marked
    | true =>
      exact cwrPending_cr _ _ _
  · intro htrig
    cases hp : TcpLayerTopTimersTickRtoShape.rtoProbe r with
    | false => exact hrtwCut hp
    | true =>
      obtain ⟨hzp, hcong⟩ := probeLog hp
      have hcr : cr = false := by simp [cr, hp]
      have hredEq : row.ecn.reduced_until = r.ecn.reduced_until := by simpa [hp] using reduced
      rw [esDef, hcong, hcr,
        TcpLayerTopTimersTickRtoRmiLog.reducedThisWindow_backoff_probe _ _ _ _ _ hzp]
      exact rtwOld (by simpa only [unaKept, hdeKept, hredEq] using htrig)
  · intro _ i x more received _ _ _ _ _ _ _ noExpiry
    have old : i < (entries inc.log).length := by
      by_contra after
      have found : es[i - (entries inc.log).length]? = some (.received x more) := by
        simpa only [List.getElem?_append_right (Nat.le_of_not_gt after)] using received
      exact (backoff_nonTxRx (List.mem_of_getElem? found)).2.1 x more rfl
    have expiryInLog : (entries inc.log).length < (entries inc.log ++ es).length := by
      rw [esDef, rtoBackoffEntries_eq]
      simp
    have expiry : (entries inc.log ++ es)[(entries inc.log).length]? =
        some (.timerExpired t) := by
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, esDef, rtoBackoffEntries_eq]
      rfl
    have missing := noExpiry _ old expiryInLog _ expiry
    cases missing
  · cases hp : TcpLayerTopTimersTickRtoShape.rtoProbe r with
    | false =>
      exact TcpLayerTopInv.reductionWindow_at_sent
        ((hlastRed hp).trans
          (congrArg some (TcpLayerTopTimersTickRtoRmiLog.sentNew_backoff _ _ _ _ _ _ _).symm))
        ruNew (cover hp)
    | true =>
      obtain ⟨hzp, hcong⟩ := probeLog hp
      have hcr : cr = false := by simp [cr, hp]
      have hredEq : row.ecn.reduced_until = r.ecn.reduced_until := by simpa [hp] using reduced
      have hlastKeep : lastReductionOffset inc.agreed (entries inc.log ++ es) =
          lastReductionOffset inc.agreed (entries inc.log) := by
        rw [esDef, hcong, hcr]
        exact TcpLayerTopTimersTickRtoRmiLog.lastReductionOffset_backoff_probe _ _ _ _ _ hzp
      have hsnKeep : sentNew inc.agreed (entries inc.log ++ es) =
          sentNew inc.agreed (entries inc.log) :=
        TcpLayerTopTimersTickRtoRmiLog.sentNew_backoff _ _ _ _ _ _ _
      refine ⟨?_, ruNew, ?_⟩
      · intro htrig
        have htrig' : r.send.una.val < r.ecn.reduced_until.val ∨
            (TcpLayerTier1.eceDataEnd r.send).val ≤ r.ecn.reduced_until.val := by
          simpa only [unaKept, hdeKept, hredEq] using htrig
        obtain ⟨off, hoff, h1, h2⟩ := winOld htrig'
        refine ⟨off, hlastKeep.trans hoff, ?_, ?_⟩
        · intro hlt
          rw [hsnKeep, hcr]
          simpa only [unaKept, hredEq, cwOpt] using h1 (by simpa only [unaKept, hredEq] using hlt)
        · intro hle
          rw [hsnKeep]
          exact h2 (by simpa only [hdeKept, hredEq] using hle)
      · simpa only [TcpLayerTopInv.MarkerCovers, hlastKeep, hsnKeep, hdeKept, issKept, hredEq] using
          guardOld

/-- A timeout keeps the current stall and either carries its earlier delivery
report or appends the report when the threshold has been reached. -/
theorem retrans_sync_backoff {row : conn.Conn Bf Rn} {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (bounds : HasFourTuple r.state → RowBounds r)
    (unchanged : ∀ p, p ∉ TcpLayerTopTimersTickRtoShape.backoffChangedParts → p.Same r row)
    (notTimeWait : r.state ≠ .TimeWait)
    (r2Syn : r.retrans.r2_syn_ms = 180000#u64)
    (count : (rtoExpiryCount r).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (UInt32.ofNat r.send.una.val)) U8.max)
    (synProbe : SynNoProbeAnswered r inc)
    (unaSince : row.retrans.una_since = r.retrans.una_since)
    (probeSince : row.retrans.probe_since = r.retrans.probe_since)
    (advice : row.retrans.r1_advised = true ↔
      r.retrans.r1_advised = true ∨ TcpLayerTopTimersTickRtoShape.RtoR1Due r now)
    (c' : congestion.Congestion) :
    Fld.retrans_sync.holds deviceMtu lwB lwE l nm row
      (Inc.appendOwn inc ((rtoEntries inc r c' now).map Ev.entry)) := by
  let t := now.val
  let cong := rtoCong inc r c'
  let cr := !TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto
  let na := rtoR1Hit r now
  let rep := rtoR1Report r now
  change Fld.retrans_sync.holds deviceMtu lwB lwE l nm row
    (Inc.appendOwn inc ((rtoBackoffEntries t cong cr na rep).map Ev.entry))
  have sameState : row.state = r.state := unchanged .state (by decide)
  have sameUna : row.send.una = r.send.una := unchanged .sendUna (by decide)
  have sameMax : row.send.max = r.send.max := unchanged .sendMax (by decide)
  have sameIdle : row.idle = r.idle := unchanged .idle (by decide)
  have sameWhen : row.outstanding_since = r.outstanding_since := unchanged .outstandingSince (by decide)
  have sameWindow : row.send.window = r.send.window := unchanged .sendWindow (by decide)
  set es : List (Entry Msg) := rtoBackoffEntries t cong cr na rep
  have hentries : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  simp only [Fld.holds, appendOwn_agreed, hentries, sameState, sameUna, sameMax, sameIdle,
    sameWhen, sameWindow, unaSince, probeSince]
  intro four outstanding
  obtain ⟨issUna, _, flight⟩ := bounds four
  obtain ⟨iss, una, sentMax, _⟩ := hrm.snd_sync four (by omega)
  set y := UInt32.ofNat r.send.una.val
  have out : TcpProtoSpec.outstanding (sndState inc.agreed (proj (entries inc.log))) y = true := by
    change TcpProtoSpec.outstanding (sndState inc.agreed inc.proto) y = true
    exact outstanding_una_of _ _ _ (by rw [iss]; rfl) una sentMax outstanding flight
  obtain ⟨oldStall, oldWhen, oldProbe, oldReport⟩ := hrm.retrans_sync four outstanding
  obtain ⟨_, stall, _, _⟩ := stall_append tcpEndpointConfig inc.agreed y t es (entries inc.log)
    (fun _ mem => stallQuiet_of_backoff mem) out
  have probes := TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet inc.agreed y es
    (entries inc.log) (fun _ mem => stallQuiet_of_backoff mem) out
  refine ⟨stall.trans oldStall, oldWhen,
    fun zero => probes.trans (oldProbe zero), ?_⟩
  intro advised enabled
  have reportsKept : reportsOn tcpEndpointConfig (entries inc.log ++ es) =
      reportsOn tcpEndpointConfig (entries inc.log) := by
    simp only [es, reportsOn, settingsNow, Settings.read, lastCall_backoff]
  rw [reportsKept] at enabled
  by_cases earlier : r.retrans.r1_advised = true
  · obtain ⟨k, time, same, reached, atReport⟩ := oldReport earlier enabled
    have hkl : k < (entries inc.log).length := same.elim (·.1) (·.1)
    have calm : TcpLayerTopRowRecovery.Calm inc.agreed (entries inc.log) es := by
      show TcpLayerTopRowRecovery.Calm _ _ (rtoBackoffEntries t cong cr na rep)
      rw [TcpLayerTopRowRecovery.backoff_shape]
      exact TcpLayerTopRowRecovery.Calm.timer (TcpLayerTopRowRecovery.backoffTail_quiet t cong cr na rep)
    exact ⟨k, time, TcpLayerTopRowRecovery.sameR1Stall_append_calm calm same,
      by rwa [List.take_append_of_le_length (Nat.le_of_lt hkl)],
      by rwa [List.getElem?_append_left hkl]⟩
  · have due := (advice.mp advised).resolve_left earlier
    have r1Hit : rtoR1Hit r now = true := (rtoR1Hit_iff r now).mpr due
    have switch := hrm.settings_sync.2.2.2.2.2.2.1
    rw [enabled] at switch
    have on : r.settings.reports = .On := by
      cases h : r.settings.reports <;> simp [h] at switch ⊢
    have appended : rep = true := by
      simp [rep, rtoR1Report, r1Hit, earlier, on]
    have esDef : es = rtoBackoffEntries t cong cr na true := by
      simp [es, appended]
    rw [esDef]
    have hit := (rto_r1_cond hrm four notTimeWait issUna outstanding flight r2Syn count synProbe
      r1Hit).2.1
    obtain ⟨k, same, reached, atReport⟩ := report_stall_after_expiry tcpEndpointConfig
      inc.agreed (entries inc.log) y t cong cr na out hit
    exact ⟨k, t, Or.inl same, reached, atReport⟩

/-- The emitted prefix and the new outstanding interval preserve the
resend relation for both retransmitted and newly sent positions. -/
theorem timer_resent_range_sent {row : conn.Conn Bf Rn} {after : Inc Msg}
    {net : Network} {cfg : LocalConfig}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (four : HasFourTuple r.state) (issUna : r.send.iss.val ≤ r.send.una.val)
    (unaMax : r.send.una.val ≤ r.send.max.val)
    (span : row.send.max.val - r.send.una.val ≤ 1073741826)
    (prior : TimerResentRange r inc)
    (frontier : r.send_cold.timer_resent_end.val ≤ r.send.max.val)
    (shape : ShapeOk (entries inc.log))
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (x : Tx) (more : SendMore) (seqNo endSeq : U64) (synFlags : U8) (inTimeout : Bool)
    (sameUna : row.send.una = r.send.una)
    (afterLog : entries after.log = entries inc.log ++ [.sent x more])
    (settings : after.agreed = inc.agreed)
    (emitted : row.send_cold.timer_resent_end.val =
      TcpLayerTopTimersEmitSent.timerResentEndAfter r.send_cold r.send.una r.send.iss
        seqNo r.send.max endSeq r.send.window synFlags inTimeout)
    (active : (timerResentPosition inc.agreed (entries inc.log) 0).1 = inTimeout)
    (cover : ∀ pos, r.send.una.val ≤ pos → pos < r.send.max.val →
      retransmits inc.agreed inc.proto x.seg (UInt32.ofNat pos) =
        decide (seqNo.val ≤ pos ∧ pos < endSeq.val))
    (permitted : (!zeroWindowRegime inc.agreed inc.proto ||
      x.seg.header.flags.syn) = decide (0 < r.send.window.val ∨ synFlags ≠ 0#u8 ∨ r.send.una = r.send.iss))
    (adjacent : inTimeout = true → 0 < r.send.window.val ∨ synFlags ≠ 0#u8 ∨ r.send.una = r.send.iss →
      seqNo.val < r.send.max.val → seqNo.val < endSeq.val →
      seqNo.val ≤ max r.send.una.val r.send_cold.timer_resent_end.val) :
    TimerResentRange row after := by
  intro pos start finish
  rw [sameUna] at start
  rw [settings, afterLog]
  by_cases wasOutstanding : pos < r.send.max.val
  · exact timer_resent_position_sent inc.agreed (entries inc.log) x more r.send_cold
      r.send.una r.send.iss seqNo r.send.max endSeq r.send.window synFlags inTimeout pos
      row.send_cold.timer_resent_end.val emitted start wasOutstanding
      (prior pos start wasOutstanding)
      ((TcpLayerTopDataProcRetransObs.timerResentPosition_active_independent
        inc.agreed (entries inc.log) (UInt32.ofNat pos) 0).trans active)
      (cover pos start wasOutstanding) permitted
      (fun on permitted left right => adjacent on permitted (by omega) (by omega))
  · have notOutstanding : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat pos) = false := by
      by_cases sentSyn : r.send.iss.val < r.send.max.val
      · obtain ⟨iss, una, sentMax, _⟩ := hrm.snd_sync four sentSyn
        unfold outstanding
        rw [iss, una, sentMax]
        simp only [Option.isSome_some, Bool.true_and, Bool.eq_false_iff]
        intro covered
        rw [TcpLayerTopDataProcPos.inRange32_iff_nat,
          TcpLayerTopDataProcPos.ofNat32_sub_toNat start (by omega),
          TcpLayerTopDataProcPos.ofNat32_sub_toNat unaMax (by omega)] at covered
        omega
      · have none := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
          (hrm.unsent_syn_no_syns four (by omega)).1
        simp [outstanding, none]
    rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_sent_unmarked_of_new_position
      inc.agreed (entries inc.log) shape events x more (UInt32.ofNat pos) notOutstanding]
    have endBound : row.send_cold.timer_resent_end.val ≤ r.send.max.val := by
      rw [emitted]
      unfold TcpLayerTopTimersEmitSent.timerResentEndAfter
      split <;> omega
    exact (decide_eq_false (by omega)).symm

#print axioms timer_resent_range_sent

/-- **The congestion entry of an RTO backoff** meets the congestion rules: cwnd is one
SMSS, ssthresh is held on a repeated timeout and is the loss threshold otherwise. -/
theorem rto_cong_cond {net : Network} {now : U64} (c' : congestion.Congestion)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hest : established inc.agreed inc.proto = true)
    (hcw : c'.cwnd = r.congestion.mss) (hmss : c'.mss = r.congestion.mss)
    (hss : c'.ssthresh.val = (if r.send.una < r.send_cold.timer_resent_end then r.congestion.ssthresh.val
      else lossThresholdFor (cubicOn (entries inc.log)) (r.send.max.val - r.send.una.val)
        r.congestion.mss.val))
    (hresent : ResentByTimerSync r inc) :
    TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log ++ [.timerExpired now.val])
      now.val (.congestion ⟨c'.cwnd.val, c'.ssthresh.val, c'.mss.val⟩) := by
  obtain ⟨⟨pc, hpc, _, hpcs, _⟩, _, hmssle, _⟩ := hrm.cong_sync hft hest
  have hcn : congestionNow (entries inc.log ++ [.timerExpired now.val]) =
      congestionNow (entries inc.log) :=
    TcpLayerTopTimersTickRtoRmiLog.congestionNow_backoff (entries inc.log) now.val none false
      false false
  have hproj : proj (entries inc.log ++ [Entry.timerExpired now.val]) = inc.proto :=
    TcpLayerTopTimersTickRfc.proj_snoc_timerExpired _ _
  have heo := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm hft hiss
    (Nat.le_of_lt (show r.incarnation.send.una.val < r.incarnation.send.max.val from hlt)) hdiff
  simp only [hlt, ↓reduceIte] at heo
  refine ⟨?_, ?_, ?_⟩
  · rw [hcn, hpc]
    apply timeout_step_ok
    · change earliestOutstanding inc.agreed inc.proto ≠ none
      rw [heo]; simp
    · show c'.cwnd.val ≤ c'.mss.val
      rw [hcw, hmss]
    · change (if resentByTimer inc.agreed (entries inc.log) = true then c'.ssthresh.val = pc.ssthresh
        else c'.ssthresh.val ≤ lossThresholdFor (cubicOn (entries inc.log))
          (flightSize inc.agreed inc.proto) c'.mss.val)
      rw [hresent hest, flightSize_of_row hrm hft hiss hlt hdiff, hmss]
      by_cases resent : r.send.una < r.send_cold.timer_resent_end <;>
        simp [resent] at hss ⊢ <;> omega
  · show c'.mss.val ≤ sendMssNow net.version inc.agreed (proj (entries inc.log ++ [.timerExpired now.val]))
    rw [hproj]
    have hps : (peerSyn inc.proto).isSome = true := by
      unfold established at hest
      simp only [Bool.and_eq_true] at hest
      exact hest.1
    unfold sendMssNow
    rw [hps, hmss]
    simp only [↓reduceIte]
    omega
  · intro pc0 _
    show c'.cwnd.val ≤ pc0.cwnd + c'.mss.val
    rw [hcw, hmss]
    omega

/-- The congestion record after the expiry meets the congestion rules and keeps
SMSS within the current path's cap and at the previous record's SMSS. -/
theorem rto_cong_record {lcfg : LocalConfig} {net : Network} {now : U64}
    (c' : congestion.Congestion)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hest : established inc.agreed inc.proto = true)
    (hcw : c'.cwnd = r.congestion.mss) (hmss : c'.mss = r.congestion.mss)
    (hss : c'.ssthresh.val = (if r.send.una < r.send_cold.timer_resent_end then r.congestion.ssthresh.val
      else lossThresholdFor (cubicOn (entries inc.log)) (r.send.max.val - r.send.una.val)
        r.congestion.mss.val))
    (hresent : ResentByTimerSync r inc)
    (hcap : r.congestion.mss.val ≤ smssCap lcfg net inc.agreed (entries inc.log)) :
    TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log ++ [.timerExpired now.val])
      now.val (.congestion ⟨c'.cwnd.val, c'.ssthresh.val, c'.mss.val⟩) ∧
    CongestionRecordOk lcfg net inc.agreed (entries inc.log ++ [.timerExpired now.val])
      ⟨c'.cwnd.val, c'.ssthresh.val, c'.mss.val⟩ := by
  have cond : TimerAuxCond net tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.timerExpired now.val]) now.val
      (.congestion ⟨c'.cwnd.val, c'.ssthresh.val, c'.mss.val⟩) :=
    rto_cong_cond c' hrm hft hiss hlt hdiff hest hcw hmss hss hresent
  have step : CongestionStepOk inc.agreed (entries inc.log ++ [.timerExpired now.val])
      (congestionNow (entries inc.log ++ [.timerExpired now.val]))
      ⟨c'.cwnd.val, c'.ssthresh.val, c'.mss.val⟩ := cond.1
  have capped : c'.mss.val ≤ smssCap lcfg net inc.agreed (entries inc.log ++ [.timerExpired now.val]) := by
    rw [TcpLayerTopTimersAuxRfc.smssCap_snoc_timerExpired, hmss]
    exact hcap
  refine ⟨cond, step, capped, ?_⟩
  · intro pc hpc
    left
    obtain ⟨⟨pc0, hpc0, _, _, hpcs⟩, _⟩ := hrm.cong_sync hft hest
    have hcn : congestionNow (entries inc.log ++ [.timerExpired now.val]) =
        congestionNow (entries inc.log) :=
      TcpLayerTopTimersTickRtoRmiLog.congestionNow_backoff (entries inc.log) now.val none false
        false false
    rw [hcn, hpc0] at hpc
    have same := Option.some.inj hpc
    subst same
    show c'.mss.val ≤ _
    rw [hpcs, hmss]

/-- The R1 report after the expiry: the earliest RTO position reached its
counted R1 threshold and no zero-window probe was answered. -/
theorem rto_r1_record {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hntw : r.state ≠ .TimeWait)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hr2s : r.retrans.r2_syn_ms = 180000#u64)
    (hcount : (rtoExpiryCount r).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (UInt32.ofNat r.send.una.val)) U8.max)
    (hsyn_no_pa : SynNoProbeAnswered r inc)
    (hhit : rtoR1Hit r now = true) :
    ∃ y n, earliestRtoPosition inc.agreed (entries inc.log) = some y ∧
      (thresholds tcpEndpointConfig inc.agreed (entries inc.log) y).1 = .timeouts n ∧
      n ≤ retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val]) y ∧
      probesAnswered inc.agreed (proj (entries inc.log)) = false := by
  obtain ⟨heo, _, hpa⟩ := rto_r1_cond hrm hft hntw hiss hlt hdiff hr2s hcount hsyn_no_pa hhit
  obtain ⟨_, counted, _⟩ := (rtoR1Hit_iff r now).mp hhit
  have hsa := synAcked_false_iff hrm hft hiss hlt
  have threshold := TcpLayerTopTimersRtoRfc.thresholds_of_row hrm hft hiss hlt hr2s hsa
  dsimp only at threshold
  refine ⟨UInt32.ofNat r.send.una.val, 3, by simp [earliestRtoPosition, heo],
    by rw [threshold], ?_, hpa⟩
  have native : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
  rw [native, hcount] at counted
  exact le_trans counted (Nat.min_le_left _ _)

end

section

open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickSlot

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The actual timeout either retains the old loss window or saves the
episode it ends, with the window's width in the lifted sequence space. -/
theorem previous_loss_backoff {l : List (CallsEv Msg)} {nm : Nat}
    {r row : conn.Conn Bf Rn} {inc : Inc Msg} {clk : U64}
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm r inc)
    (four : HasFourTuple r.state) (establishedBefore : established inc.agreed inc.proto = true)
    (hasSent : r.send.iss.val < r.send.max.val)
    (maxBelow : r.send.max.val < seq.LIMIT.val)
    (flight : r.send.max.val - r.send.una.val ≤ 1073741826)
    (una : row.send.una = r.send.una) (loss : LossWindowBackoff r row)
    (episodeSpan : r.congestion.recovery = .Fast →
      r.send.max.val + max r.send_cold.loss_flight.val 1 - (r.congestion.recover.val + 1) < 2147483648)
    (savedFlight : r.congestion.recovery = .Fast → r.send_cold.loss_flight.val ≤ 1073741821) :
    rowPreviousLoss row (Inc.appendOwn inc ((rtoEntries inc r row.congestion clk).map Ev.entry)) := by
  let es := rtoEntries inc r row.congestion clk
  obtain ⟨_, _, _, _, _, wasFast, wasRecovering, activeEpisode, _, _, _, oldHistory⟩ :=
    hrm.cong_sync four establishedBefore
  have logAfter : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  have episodes := lossEpisode_backoff inc.agreed (entries inc.log) clk.val
    (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
  unfold rowPreviousLoss
  rw [appendOwn_agreed, logAfter]
  have previous : (lossEpisode inc.agreed (entries inc.log ++ es)).2 =
      prevAfterTimeout inc.agreed (entries inc.log) := congrArg Prod.snd episodes
  have episodes' : lossEpisode inc.agreed (entries inc.log ++ es) =
      (none, prevAfterTimeout inc.agreed (entries inc.log)) := episodes
  rw [episodes']
  dsimp only
  unfold prevAfterTimeout
  cases oldEpisode : (lossEpisode inc.agreed (entries inc.log)).1 with
  | none =>
    have quiet : r.congestion.recovery ≠ .Fast := by
      intro fast
      rcases wasFast.mp fast with recovering | lossActive
      · have impossible := wasRecovering recovering
        rw [oldEpisode] at impossible
        cases impossible
      · rw [oldEpisode] at lossActive
        cases lossActive
    obtain ⟨start, finish⟩ := loss.2.2 quiet
    have old := oldHistory.1
    unfold rowPreviousLoss at old
    rw [oldEpisode] at old
    rw [start, finish, una]
    exact old
  | some active =>
    have fast : r.congestion.recovery = .Fast :=
      wasFast.mpr (Or.inr (by rw [oldEpisode]; rfl))
    obtain ⟨recover, oldFlight, unaRecover, recoverMax, _⟩ := activeEpisode active oldEpisode
    obtain ⟨start, finish⟩ := loss.2.1 fast
    have window := episodeSpan fast
    have saved := savedFlight fast
    have liftLimit : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    have farLimit := seq.FAR_val
    have startBelow : r.congestion.recover.val + 1 ≤ seq.FAR.val := by omega
    have endBelow : r.send.max.val + max r.send_cold.loss_flight.val 1 ≤ seq.FAR.val := by omega
    rw [Nat.min_eq_left startBelow] at start
    rw [Nat.min_eq_left endBelow] at finish
    have positiveSpan : 1 ≤ max r.send_cold.loss_flight.val 1 := Nat.le_max_right _ _
    have nxt := (hrm.snd_sync four hasSent).2.2.1
    refine ⟨?_, start ▸ recover.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro empty
      rw [empty] at finish
      have zero : (0#u64 : U64).val = 0 := rfl
      omega
    · change UInt32.ofNat row.send_cold.prev_loss_end.val =
        (sndState inc.agreed inc.proto).nxt + UInt32.ofNat (max active.flight 1)
      rw [finish, nxt, oldFlight, UInt32.ofNat_add]
    · omega
    · intro _
      rw [una]
      omega
    · omega
    · rw [una]
      omega
    · rw [una]
      omega

/-- The ordinary timeout updates the row's report flags and the host queue
with the same first R1 report. -/
theorem backoff_reports {r row : conn.Conn Bf Rn} {inc : Inc Msg} {clk : U64}
    {l : List (CallsEv Msg)} {nm : Nat}
    (fields : BackoffHostFields r row clk)
    (pending : r.reports.pending = true ↔ rowPendingReports r ≠ []) :
    let es := rtoEntries inc r row.congestion clk
    (row.reports.pending = true ↔ rowPendingReports row ≠ []) ∧
    ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ report, (nm, report) ∈ prs ↔ report ∈ rowPendingReports r) →
      ∃ prs', pendingReports (l ++ es.map (closeEv nm inc.pair)) = some prs' ∧
        prs'.Nodup ∧
        ∀ n report, (n, report) ∈ prs' ↔
          ((n, report) ∈ prs ∧ n ≠ nm) ∨ (n = nm ∧ report ∈ rowPendingReports row) := by
  dsimp only
  have hit : rtoR1Hit r clk = true ↔ RtoR1Due r clk := rtoR1Hit_iff r clk
  have reportFlags :
      (row.reports.pending = true ↔ rowPendingReports row ≠ []) ∧
      (∀ report, report ∈ rowPendingReports row ↔ report ∈ rowPendingReports r ∨
        (rtoR1Report r clk = true ∧ report = .excessiveRetransmission)) := by
    cases reached : rtoR1Hit r clk with
    | false =>
      have notDue : ¬ RtoR1Due r clk := fun due => by
        have impossible := hit.mpr due
        rw [reached] at impossible
        cases impossible
      have reports := (fields.no_advice notDue).1
      refine ⟨?_, ?_⟩
      · simpa only [rowPendingReports, reports] using pending
      · intro report
        simp [rowPendingReports, reports, rtoR1Report, reached]
    | true =>
      have reports := (fields.advice (hit.mp reached)).1
      have fresh : rtoR1Report r clk = TcpLayerTopTimersTickReturnRows.r1Fresh r := by
        cases advised : r.retrans.r1_advised <;> cases enabled : r.settings.reports <;>
          simp [rtoR1Report, reached, TcpLayerTopTimersTickReturnRows.r1Fresh, advised, enabled]
      refine ⟨TcpLayerTopTimersTickReturnEvents.pending_r1 reports pending, ?_⟩
      rw [fresh]
      exact TcpLayerTopTimersTickReturnEvents.rowPendingReports_r1 reports
  refine ⟨reportFlags.1, ?_⟩
  intro prs reads unique matched
  obtain ⟨next, readNext, uniqueNext, matchNext⟩ :=
    TcpLayerTopTimersTickReturnEvents.retEvs_prs (p := inc.pair) (t := clk.val)
      reportFlags.2 prs reads unique matched
  have foldReports (cong : Option CongestionVars) (cr na report : Bool) :
      pendingReportsFrom prs
        ((rtoBackoffEntries clk.val cong cr na report : List (Entry Msg)).map (closeEv nm inc.pair)) =
      some (if report then upsertReport prs nm .excessiveRetransmission else prs) := by
    cases cong <;> cases cr <;> cases na <;> cases report <;> rfl
  refine ⟨next, ?_, uniqueNext, matchNext⟩
  unfold pendingReports at reads readNext ⊢
  rw [pendingReportsFrom_append, reads, Option.bind_some,
    TcpLayerTopTimersTickReturnEvents.pendingReportsFrom_retAll] at readNext
  rw [pendingReportsFrom_append, reads, Option.bind_some, rtoEntries, foldReports]
  exact readNext

/-- The host reads the timeout entries in the same incarnation and keeps
the earlier incarnations in that record. -/
theorem host_reads_backoff {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {pre : List (Inc Msg)}
    {clk : U64} {r row : conn.Conn Bf Rn} {inc : Inc Msg} {nm : Nat}
    (reads : HostReads cfgOf secret 0 tcpEndpointConfig (toHostLog l) cs cookies)
    (named : nm ∈ names (toHostLog l)) (last : cs nm = pre ++ [inc])
    (before : ∀ e ∈ toHostLog l, ∀ t, e.time = some t → t ≤ clk.val)
    (live : ended inc.proto = false)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (valid : let es := rtoEntries inc r row.congestion clk
      (Inc.appendOwn inc (es.map Ev.entry)).Ok cfgOf secret 0 tcpEndpointConfig
        (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc)) :
    let es := rtoEntries inc r row.congestion clk
    HostReads cfgOf secret 0 tcpEndpointConfig (toHostLog (l ++ es.map (closeEv nm inc.pair)))
      (TcpLayerTopTimersTickReads.csAppend cs nm pre inc (es.map Ev.entry)) cookies := by
  dsimp only
  rw [toHostLog_append, TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs]
  have appended : extendMany inc ((rtoEntries inc r row.congestion clk).map Ev.entry) =
    Inc.appendOwn inc ((rtoEntries inc r row.congestion clk).map Ev.entry) := by cases inc; rfl
  refine TcpLayerTopTimersTickReads.hostReads_append_tick_reopens reads named last rfl
    (rtoEntries inc r row.congestion clk) before ?_ ?_ ?_ ?_ complete TcpLayerTopTimersTickRtoRmiLog.backoff_no_handoff (by
      rw [appended]
      exact valid)
  · intro e member
    rcases mem_backoff member with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
  · intro e member
    rcases mem_backoff member with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> trivial
  · intro t member
    rcases mem_backoff member with impossible | ⟨_, impossible⟩ | impossible | impossible | impossible <;>
      cases impossible
  · intro endedAfter
    change ended (proj (entries (extendMany inc
      ((rtoEntries inc r row.congestion clk).map Ev.entry)).log)) = true at endedAfter
    rw [extendMany_log, entries_append_map, rtoEntries, proj_backoff, ended_cw] at endedAfter
    change ended inc.proto = true at endedAfter
    rw [live] at endedAfter
    cases endedAfter

end

#print axioms rto_cong_cond
#print axioms rto_sync_backoff
#print axioms ecn_sync_backoff
#print axioms retrans_sync_backoff
#print axioms backoff_reports
#print axioms host_reads_backoff
end TcpLayerTopTimersTickRtoOk
