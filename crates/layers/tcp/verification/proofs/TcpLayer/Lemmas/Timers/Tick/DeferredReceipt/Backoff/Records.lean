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
import TcpLayer.Lemmas.Row.Recovery.Base.TimerTimeout
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Tick.Trace.RtoAfterTickRtoLive
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RetryDeferred
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.FastGate.Idle
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.R1.Tick
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Stall
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Waiting
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape

/-! # TcpLayerTopTimersTickDeferredReceipt: RowRecords after a deferred backoff -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose idleKept_fields ne_closed_of_ft
  ne_listen_of_ft)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame closeEvs_prs closeEntry_time
  closeEntry_quiet toHostLog_closeEvs)
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond timerCloseEntries
  proj_timerCloseEntries validTraceUntimed_snoc_closed)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount rtoExpiryCount_of_eligible)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit RtoR1Due)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit R1Marked TwDue tick_tail_stopped)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)
open TcpLayerTopTimersTickEcnShape (TickEcnRelease cong_clean_of_row ended_of_nextStart_listen)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred DeferredDeadlineDue backoffKept
  listen_sync_backoff ack_timer_unacked_backoff karn_sync_backoff)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickDeferredReceipt

section UnifiedBranches
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Every entry after the expiry of an RTO backoff is quiet for the row records. -/
private theorem quiet_of_restKind {t : Nat} {e : Entry Msg} (h : RestKind t e) :
    TcpLayerTopRowRecovery.Quiet e := by
  rcases h with ⟨c, rfl⟩ | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inr ⟨t, rfl⟩, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩

/-- **The row records across `backoff_waiting_first`.** A waiting deferred first send
(SND.UNA = SND.MAX, `first_handoff = Deferred`) whose RTO backs off keeps its records against
the log with the expiry, the negative advice and the R1 report appended: nothing is
outstanding, so the recovery ends, the Limited Transmit count and the SACK board read
nothing new; the deferred origin and its position stay, and its counted expiries are the
native count (RFC 6298 section 5.5, RFC 1122 section 4.2.3.5); the estimate is kept
(the spec's expiry and `Estimator::expire` both leave SRTT and RTTVAR). -/
theorem deferred_backoff_rowRecords
    {l : List (CallsEv Msg)} {nm : Nat}
    {row rowI row1 marked : conn.Conn Bf Rn} {rtt' : fictionet_core.rtt.Tcp} {deadline now : U64}
    {inc : Inc Msg} {na rep : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    (hr0 : RowRecords deviceMtu (runsLaw laws) row inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (hft : HasFourTuple row.state) (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (synUna : row.state = .SynReceived → row.send.una = row.send.iss)
    (hnext : row.send.next = row.send.max)
    (hsynSent : row.state ≠ .SynSent → row.state ≠ .SynReceived →
      row.send.iss.val < row.send.max.val)
    (hdef : row.retrans.first_handoff = .Deferred)
    (horig : DeferredOriginFacts row inc)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened staleOffer handedOff cookie)
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (hwf : WaitingRowFields row rowI row1 marked rtt' deadline now)
    (hle : row.now.val ≤ now.val)
    (since : row1.retrans.retry_since = row.retrans.retry_since)
    (handoff : row1.retrans.first_handoff = row.retrans.first_handoff)
    (probeSeen : row1.retrans.probe_seen = row.retrans.probe_seen)
    (probeSince : row1.retrans.probe_since = row.retrans.probe_since)
    (count : row1.retrans.retransmissions = rtoExpiryCount row)
    (estimate : (RttProofs.tcp row1.rtt).estimate = (RttProofs.tcp row.rtt).estimate)
    (lastSend : row1.incarnation.last_send = row.incarnation.last_send)
    (doubled : row1.rtt.rto.val = min 60000 (2 * row.rtt.rto.val))
    (set_ : row1.timers.retransmit.val = min (now.val + row1.rtt.rto.val) seq.FAR.val)
    (retryLe : row.retrans.retry_since.val ≤ now.val)
    (floor : 1000 ≤ row.rtt.rto.val)
    (due : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (_isn : row1.isn = row.isn) (armed : row.timers.retransmit ≠ seq.FAR)
    (advised : row1.retrans.r1_advised = true ↔
      row.retrans.r1_advised = true ∨ TcpLayerTopTimersTickRtoShape.RtoR1Due row now)
    (hna : na = TcpLayerTopTimersTickRtoCond.rtoR1Hit row now)
    (hrep : TcpLayerTopTimersTickRtoCond.rtoR1Hit row now = true → row.retrans.r1_advised = false →
      row.settings.reports = .On → rep = true) :
    RowRecords deviceMtu (runsLaw laws) row1
      (Inc.appendOwn inc ((rtoBackoffEntries now.val none false na rep).map Ev.entry)) := by
  set inc' := Inc.appendOwn inc ((rtoBackoffEntries now.val none false na rep : List (Entry Msg)).map Ev.entry)
  have hag : inc'.agreed = inc.agreed := rfl
  have hent0 : entries inc'.log = entries inc.log ++ rtoBackoffEntries now.val none false na rep := by
    rw [appendOwn_entries, entries_map_entry]
  have hent : entries inc'.log =
      (entries inc.log ++ [.timerExpired now.val]) ++ backoffRest now.val none false na rep := by
    rw [hent0, append_backoff_eq]
  have hq : ∀ e ∈ (backoffRest now.val none false na rep : List (Entry Msg)),
      TcpLayerTopRowRecovery.Quiet e := fun e he => quiet_of_restKind (restKind_of_mem he)
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [hent0, TcpLayerTopTimersRtoRfc.proj_rtoBackoffEntries]
    rfl
  have heo : earliestOutstanding inc.agreed inc.proto = none :=
    TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
  have heo' : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := heo
  have hnot_lt : ¬ row.send.una.val < row.send.max.val := by
    rw [huna]; exact Nat.lt_irrefl _
  obtain ⟨hrec0, hrd0, hpath0, _⟩ := hr0
  obtain ⟨hpos0, _, _⟩ := hrec0.retryDeferred hft huna hdef
  have hcount := (deferred_rtoStallSince_and_count (now := now) hm hft hntw hiss huna hdef hrec0
    horig htr armed).2.2.2.2
  have g_ecn_ece : row1.ecn.ece_owed = row.ecn.ece_owed := by rw [hwf.ecn]
  have g_hold : row1.ecn.timer_hold = false := by rw [hwf.ecn]
  have g_tsb : row1.send_cold.ts_bytes = row.send_cold.ts_bytes := by rw [hwf.send_cold]
  have g_tsa : row1.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := by rw [hwf.send_cold]
  have g_ple : row1.send_cold.prev_loss_end = row.send_cold.prev_loss_end := by rw [hwf.send_cold]
  have g_pmss : row1.send_cold.path_mss = row.send_cold.path_mss := by rw [hwf.send_cold]
  have hnow1 : row.now.val ≤ row1.now.val := by rw [hwf.now]; exact hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `RowRecovery row1 inc'`
    refine
      TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by rw [hwf.send, huna]))
      { r1 := fun _ => by
          have notFast : row.congestion.recovery ≠ .Fast := by
            by_cases hsent : row.send.iss.val < row.send.max.val
            · exact TcpLayerTopRowRecovery.not_fast_of_idle_row hrec0 hrd0.fast_una_le hft hsent
                (congrArg UScalar.val huna)
            · by_cases hss : row.state = .SynSent
              · exact (hrd0.syn_sent hss).not_fast
              · by_cases hsr : row.state = .SynReceived
                · exact (hrd0.syn_recv_fresh hsr).not_fast
                · exact absurd (hsynSent hss hsr) hsent
          have finite : row.retrans.retry_since.val < seq.FAR.val := by
            apply (TcpLayerTopTimersTickDeferredReceipt.u64_lt_far_iff _).mpr
            intro far
            exact armed (hrec0.una_since_far hft (Or.inr hdef) far)
          refine hrec0.r1.rto_with (now := now) (cong := none) (cr := false) hm hft
            (fun _ => hft) (Or.inr hdef) hpos0 finite (by rw [hwf.send]) (by rw [hwf.send])
            (by rw [hwf.send]) (TcpEffect.resendAnswered_frame hwf.probe_answered hwf.send) probeSince
            (by rw [hwf.settings]) count hcount
            advised (fun _ => ?_) hag
            (by rw [hent0, TcpLayerTopRowRecovery.backoff_shape]) hna hrep
          rw [hwf.congestion, hwf.send]
          exact ⟨Nat.le_refl _, notFast⟩
        iw_count := TcpLayerTopRowIwCount.IwCount.of_same hrec0.iw_count (fun f => hwf.state ▸ f)
          (by rw [hwf.send]) (by rw [hwf.send]) (by rw [hwf.send]) (by rw [hwf.send])
          (by rw [hwf.send_buffer]) hwf.cold_iw (by rw [hwf.send_cold]) (by rw [hwf.congestion])
          (by rw [hwf.congestion]) (by rw [hwf.congestion])
          (TcpLayerTopRowRecovery.iwLogKept_append_silent
            (es := Entry.timerExpired now.val :: backoffRest now.val none false na rep)
            hag (by rw [hent]; simp) (fun e he => by
            rcases List.mem_cons.mp he with rfl | h
            · exact Or.inl rfl
            · exact (hq e h).silent))
          (fun t => by rw [← hwf.state]; exact t)
        lt_credit := fun f _ _ c => absurd (by
          rw [hwf.send_cold]
          exact hwf.marked_credit_zero (hrec0.fast_gate (hwf.state ▸ f)).2.2.1) c
        newreno_sync := fun _ hsyn => by
          rw [hwf.send] at hsyn
          exact TcpLayerTopRowRecovery.newreno_sync_heldExpiry (t := now.val) hrec0 hrd0.fast_una_le hft hsyn huna
            hdef heo' (congrArg (·.una) hwf.send) (congrArg (·.max) hwf.send)
            (by rw [hwf.congestion]) (by rw [hwf.congestion]) hag (by rw [hent]; simp) hq
        limited_sync := fun _ _ _ _ => by
          rw [hag, hent,
            TcpLayerTopRowRecovery.append_quiet_of_snoc _
              (TcpLayerTopRowRecovery.limitedSent_snoc_quiet inc.agreed) _ _ hq,
            TcpLayerTopRowRecovery.limitedSent_snoc_timer]
          exact Nat.zero_le _
        rto_sync := fun _ hsyn rp hrp => by
          rw [hwf.send, hwf.congestion]
          rw [hwf.send] at hsyn
          rw [hag, hent,
            TcpLayerTopRowRecovery.append_quiet_of_snoc _
              (TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_quiet inc.agreed) _ _ hq,
            TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_timer] at hrp
          simp only [heo', Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrp
          -- nothing is outstanding, so no post-RTO RecoveryPoint stands (`rto_sync`)
          have old := hrec0.rto_sync hft hsyn rp hrp
          have hu := congrArg UScalar.val huna
          exfalso
          omega
        handoff_sync := fun _ _ => by
          rw [handoff, hdef]
          refine ⟨fun _ => ?_, fun h0 => by cases h0⟩
          obtain ⟨o, ho, hseq, htime, _, _⟩ := (hrec0.handoff_sync hft huna).1 hdef
          have hpos1 : earliestRtoPosition inc.agreed (entries inc.log ++ [.timerExpired now.val]) =
              some (UInt32.ofNat row.send.una.val) := by
            rw [earliestRtoPosition_snoc_timer, hpos0]
          obtain ⟨p1, _, p3⟩ := TcpLayerTopRowRecovery.rto_append_quiet inc.agreed _ _ hq _ hpos1
          refine ⟨o, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hag, hent,
              TcpLayerTopRowRecovery.append_quiet_of_snoc _
                (TcpLayerTopRowRecovery.deferredRtoOrigin_snoc_quiet inc.agreed) _ _ hq,
              deferredRtoOrigin_snoc_timer, ho]
          · rw [hwf.send]; exact hseq
          · rw [since]; exact htime
          · rw [hag, hent, hwf.send]; exact p1
          · rw [count, hag, hent, hwf.send, p3]; exact hcount
        syn_resent_timeout := fun hss hsyns => by
          rw [hproto] at hsyns
          rw [hwf.congestion]
          exact hrec0.syn_resent_timeout (hwf.state ▸ hss) hsyns
        karn_unsampled := TcpLayerTopRowRecovery.karnUnsampled_of_timeout hent hq
        rto_est_sync := fun _ => by
          have hepos : (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true := by
            rw [hpos0]; rfl
          rw [estimate, hag, hent0, rtoAfter_backoff,
            TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_timerExpired _ _ _ _ hepos]
          exact hrec0.rto_est_sync hft
        last_send_sync := fun _ t0 ht0 => by
          unfold TcpLayerTopRowRecovery.lastTextSendAt at ht0
          change ((txs inc'.proto).filter _).getLast?.map _ = some t0 at ht0
          rw [hproto] at ht0
          rw [lastSend]
          exact hrec0.last_send_sync hft t0 ht0
        deferred_origin := fun _ =>
          { unheld_deferred := fun _ _ _ _ _ _ => by rw [handoff, hdef]
            flight_no_handoff := fun hfl => by
              rw [hwf.send] at hfl; exact absurd hfl hnot_lt
            non_live_no_handoff := fun hnl => by
              rw [hwf.state] at hnl; rw [handoff]
              exact (hrec0.deferred_origin hft).non_live_no_handoff hnl
            fin_acked_no_handoff := fun hfw => by
              rw [hwf.state] at hfw; rw [handoff]
              exact (hrec0.deferred_origin hft).fin_acked_no_handoff hfw
            syn_prefix_sync := by
              rw [hag, hent]
              exact TcpLayerTopRowRecovery.syn_prefix_sync_append_quiet inc.agreed _ _ hq
                (TcpLayerTopRowRecovery.syn_prefix_sync_snoc_timer inc.agreed (entries inc.log)
                  now.val (hrec0.deferred_origin hft).syn_prefix_sync)
            idle_probe_sync := fun _ _ _ o ho => by
              rw [hag, hent,
                TcpLayerTopRowRecovery.append_quiet_of_snoc _
                  (TcpLayerTopRowRecovery.deferredRtoOrigin_snoc_quiet inc.agreed) _ _ hq,
                deferredRtoOrigin_snoc_timer] at ho
              rw [hwf.send, probeSince]
              exact (hrec0.deferred_origin hft).idle_probe_sync hft huna hdef o ho
            idle_probe_far := (hrec0.deferred_origin hft).idle_probe_far.of_send (fun _ => hft)
              hwf.send probeSince }
        timer_start := .of_timeout hag hent0 (by rw [hpos0]; rfl) (hm.rto_sync hft).2.2 doubled set_
          retryLe since (congrArg (·.una) hwf.send) floor due (hrec0.timer_start.whole ⟨hft, hntw⟩ (.inr hdef))
        hold_start := hrec0.hold_start.of_timeout hag hent0
          (fun f => ⟨hft, fun t => f.2 (hwf.state.trans t)⟩) set_ g_hold
        una_since_far := hrec0.una_since_far.of_armed hft (Or.inr hdef) armed since
        fast_gate := TcpLayerTopRowRecovery.FastGate.of_not_fast
          (fun _ hn => absurd (by rw [hwf.send]; exact hnext) hn)
          (fun _ hs ho => by
            rw [hwf.congestion]
            exact (hrec0.fast_gate hft).2.1 (by rw [hwf.state] at hs; exact hs)
              (by rw [hwf.agreed] at ho; exact ho))
          (fun _ => TcpLayerTopRowRecovery.LimitedOk.of_zero (by
            rw [hwf.send_cold]; exact hwf.marked_credit_zero (hrec0.fast_gate hft).2.2.1))
          (by
            rw [hwf.congestion]
            intro fast
            by_cases h1 : row.state = .SynSent
            · exact (hrd0.syn_sent h1).not_fast fast
            by_cases h2 : row.state = .SynReceived
            · exact (hrd0.syn_recv_fresh h2).not_fast fast
            exact TcpLayerTopRowRecovery.not_fast_of_idle_row hrec0 hrd0.fast_una_le hft
              (hsynSent h1 h2) (congrArg UScalar.val huna) fast)
        dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by rw [hag, hent, TcpLayerTopRowRecovery.append_quiet_of_snoc _ (TcpLayerTopRowRecovery.dupAcks_snoc_quiet inc.agreed) _ _ hq, TcpLayerTopRowRecovery.dupAcks_snoc_timer_zero])
        resent_sync := hrec0.resent_sync.timer_idle (t := now.val) (fun _ => hft) (congrArg (·.iss) hwf.send)
          (congrArg (·.una) hwf.send) (congrArg (·.max) hwf.send) (by rw [hwf.send_cold])
          (by rw [hwf.congestion]) (Nat.le_of_eq (by rw [huna])) heo' hag (by rw [hent]; simp) hq
        spec_round := TcpLayerTopRowRecovery.specRound_of_rto (t := now.val) hag (by rw [hent]; simp) hq }
  · -- `RowReads row1 inc'`: the receipt changes the timers, the RTT, what the row owes and the
    -- ECN hold and reduction, and appends timer entries.
    refine TcpLayerTopRowReads.RowReads.frame hrd0 waitingChangedParts (waiting_parts_same hwf hle)
      [.ecnHold, .reducedUntil, .persist, .limitedCredit]
      (by
        intro p hp
        cases p
        all_goals first
          | exact False.elim (hp (by decide))
          | exact handoff
          | exact hwf.challenge
          | exact probeSeen
          | exact _isn
          | exact g_ecn_ece
          | (show row1.incarnation.resend = row.incarnation.resend
             exact hwf.resend)
          | exact ⟨congrArg (·.rxt) hwf.send_cold, congrArg (·.timer_resent) hwf.send_cold⟩
          | (show row1.send_cold.active_ts_offer = row.send_cold.active_ts_offer
             rw [hwf.send_cold])
          | (show row1.send_cold.first_syn_ack = row.send_cold.first_syn_ack
             rw [hwf.send_cold]))
      (.challenge :: TcpLayerTopRowReads.RObs.protoGroups)
      (fun o ho => by
        rcases List.mem_cons.mp ho with rfl | ho
        · exact TcpLayerTopRowReads.RObs.challenge_of_append hag _ hent0
        · exact TcpLayerTopRowReads.RObs.kept_of_proto hag hproto o ho)
      TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) ?_
    reads_rest
    case syn_sent =>
        intro hss
        have hold_ss := hrd0.syn_sent
        have hss0 : row.state = .SynSent := hwf.state ▸ hss
        have sf0 := hold_ss hss0
        exact
          { ack_far := by
              rcases hwf.timers_ack_cases with hfar | hsame
              · exact hfar
              · exact hsame.trans sf0.ack_far
            unacked_zero := by rw [hwf.recv]; exact sf0.unacked_zero
            urgent_clear := by rw [hwf.recv_cold]; exact sf0.urgent_clear
            no_kept_fin := by rw [hwf.recv, hwf.recv_cold]; exact sf0.no_kept_fin
            no_owed := by rw [hag, hproto]; exact sf0.no_owed
            ts_bytes_zero := by rw [g_tsb]; exact sf0.ts_bytes_zero
            ts_bytes_at_le := by rw [g_tsa]; exact le_trans sf0.ts_bytes_at_le hnow1
            prev_loss_zero := by rw [g_ple]; exact sf0.prev_loss_zero
            ece_clear := by rw [g_ecn_ece]; exact sf0.ece_clear
            hold_clear := g_hold
            early_far := by rw [hwf.recv_cold]; exact sf0.early_far
            bytes_zero := fun t => by rw [hproto]; exact sf0.bytes_zero t
            stamps_off := by rw [hwf.agreed]; exact sf0.stamps_off
            probe_far := by rw [probeSince]; exact sf0.probe_far
            our_syn := TcpLayerTopRowReads.ourSynIss_of_same sf0.our_syn
              (congrArg (·.iss) hwf.send) (congrArg (·.max) hwf.send) (by rw [hproto])
            ecn_off := by rw [hwf.agreed]; exact sf0.ecn_off
            active := by rw [hwf.opened]; exact sf0.active
            recover_iss := by
              -- the held first segment is our SYN: SND.UNA = SND.MAX = ISS (`handoff_sent`)
              rw [hwf.congestion, hwf.send]
              show row.send.una = row.send.iss
              apply UScalar.eq_of_val_eq
              have hu := congrArg UScalar.val huna
              by_contra hne
              have hlt : row.send.iss.val < row.send.max.val := by omega
              rw [sf0.handoff_sent hlt] at hdef
              cases hdef
            handoff_sent := by rw [hwf.send, handoff]; exact sf0.handoff_sent
            not_fast := by rw [hwf.congestion]; exact sf0.not_fast
            unsent_ts_offer := by rw [hwf.send, hwf.send_cold]; exact sf0.unsent_ts_offer
            rewound_timeout := by rw [hwf.send, hwf.congestion]; exact sf0.rewound_timeout
            limited_credit_zero := by
              rw [hwf.send_cold]
              exact hwf.marked_credit_zero (fun nonzero => (nonzero sf0.limited_credit_zero).elim) }
    case fin_ack_owed =>
      rcases hwf.timers_ack_cases with hfar | hsame
      · intro _ _ _ hne; exact absurd hfar hne
      · exact TcpLayerTopRowReads.finAckOwed_of_same hrd0.fin_ack_owed hwf.state
          (congrArg (·.fin) hwf.recv) hsame hwf.ack_owed_mono
    case synack_ack =>
      exact TcpLayerTopRowReads.synAckAck_of_timer hrd0.synack_ack hrd0.syn_timers_quiet hwf.state
        (by rw [hag, hproto])
        (congrArg (·.max) hwf.send) (congrArg (·.iss) hwf.send) hwf.ack_owed_mono
        (congrArg (·.una) hwf.send) (by rw [hwf.send_cold]) hwf.ack_owed_imp
    case seat_reads =>
      intro opening unsent due
      rw [hwf.state] at opening
      have empty : row.send.max = row.send.iss := by simpa only [hwf.send] using unsent
      rw [hwf.isn] at due
      have none := (hrd0.seat_reads opening empty due).2.1
      rw [hdef] at none
      cases none
    case rto_armed => exact TcpLayerTopRowReads.rtoArmed_of_una_eq_max (by rw [hwf.send]; exact huna)
    case syn_recv_unheld => exact TcpLayerTopRowReads.synRecvUnheld_of_clear g_hold
    case syn_timers_quiet =>
      -- the receipt stops or keeps the delayed-ACK and persist deadlines and keeps the probes
      intro st
      obtain ⟨a0, p0, q0⟩ := hrd0.syn_timers_quiet (hwf.state ▸ st)
      refine ⟨?_, ?_, (waiting_parts_same hwf hle .probesUnanswered (by decide)).trans q0⟩
      · rcases hwf.timers_ack_cases with h | h
        · exact h
        · exact h.trans a0
      · rcases hwf.timers_persist_cases with ⟨h, _⟩ | h | ⟨_, first⟩
        · exact h
        · exact h.trans p0
        · exact absurd p0 first.runs
    case fast_recover_lt_ru =>
      -- SND.UNA = SND.MAX: fast recovery would have SND.UNA <= recover (`fast_una_le`) and
      -- recover + 1 <= SND.MAX (`newreno_sync`); SYN-SENT and SYN-RECEIVED have none
      refine TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast ?_
      rw [hwf.congestion]
      intro fast
      by_cases h1 : row.state = .SynSent
      · exact (hrd0.syn_sent h1).not_fast fast
      by_cases h2 : row.state = .SynReceived
      · exact (hrd0.syn_recv_fresh h2).not_fast fast
      exact TcpLayerTopRowRecovery.not_fast_of_idle_row hrec0 hrd0.fast_una_le hft
        (hsynSent h1 h2) (congrArg UScalar.val huna) fast
    case syn_recv_fresh =>
      -- the held expiry writes only `recover` of the congestion state, to SND.UNA = SND.MAX
      intro hsr
      have old := hrd0.syn_recv_fresh (hwf.state ▸ hsr)
      exact
        { mss_eq := by rw [hwf.congestion, hwf.agreed]; exact old.mss_eq
          not_fast := by rw [hwf.congestion]; exact old.not_fast
          prev_loss_zero := by rw [g_ple]; exact old.prev_loss_zero
          iw_cap := by rw [hwf.congestion]; exact old.iw_cap
          early_far := by rw [hwf.recv_cold]; exact old.early_far
          recover_iss := fun _ => by
            rw [hwf.congestion, hwf.send]
            exact synUna (hwf.state ▸ hsr) }
    case syn_recv_lost =>
      intro hsr
      rw [hwf.congestion, hwf.send, hproto]
      exact hrd0.syn_recv_lost (hwf.state ▸ hsr)
    case fw1_syn_cong =>
      intro hs hu
      rw [hwf.state] at hs
      rw [hwf.send] at hu
      have old := hrd0.fw1_syn_cong hs hu
      rw [hproto]
      exact ⟨{ mss_eq := by rw [hwf.congestion, hwf.agreed]; exact old.1.mss_eq
               not_fast := by rw [hwf.congestion]; exact old.1.not_fast
               prev_loss_zero := by rw [g_ple]; exact old.1.prev_loss_zero
               iw_cap := by rw [hwf.congestion]; exact old.1.iw_cap },
        by rw [hwf.congestion]; exact old.2⟩
    case fast_una_le =>
      intro _ _
      rw [hwf.congestion, hwf.send]
    case cwnd_le_largest =>
      intro f
      rw [hwf.congestion]
      exact hrd0.cwnd_le_largest (hwf.state ▸ f)
    case cwnd_floor =>
      exact TcpLayerTopRowReads.cwndFloor_of_kept hrd0.cwnd_floor (fun f => hwf.state ▸ f)
        (by rw [hwf.congestion]) (by rw [hwf.congestion]) (by rw [hwf.congestion])
        (by rw [hwf.congestion])
    case syn_sent_timeout =>
      intro hs ht hu
      rw [hwf.congestion] at ht ⊢
      rw [hwf.send] at hu
      exact hrd0.syn_sent_timeout (hwf.state ▸ hs) ht hu
    case mss_pos =>
      intro f
      rw [hwf.congestion]
      exact hrd0.mss_pos (hwf.state ▸ f)
    case timer_resend_cursor =>
      intro f ht
      rw [hwf.congestion] at ht
      rw [show row1.resend = row.resend from hwf.resend, hwf.send, hwf.send_cold]
      exact hrd0.timer_resend_cursor (hwf.state ▸ f) ht
    case iss_guard =>
      -- the receipt clears the hold and puts the marker at SND.MAX or ISS + 1
      exact TcpLayerTopRowReads.issGuard_of_waitingFirst g_hold
        (by rw [hwf.ecn, hwf.send])
  · -- `RowPathCong row1 inc'`
    exact hpath0.of_same (fun _ t => ⟨hft, by rw [hwf.state] at t; exact t⟩) (by rw [hwf.ends])
      g_pmss (by rw [hwf.congestion]) (by rw [hwf.agreed]) (fun _ => by rw [hproto])
      (sm := by rw [hwf.agreed]) (ss := fun h => by rwa [hwf.state] at h)
  · -- `RowSackCong (runsLaw laws) row1 inc'`
    refine { sack_board := fun _ rn hrn p hp1 hp2 => ?_
             sack_right := fun _ blk hb => ?_
             sack_above := fun _ rn hrn _ p hp1 hp2 => ?_
             sack_hist := fun _ blk hb => ?_
             sack_crossed := fun _ blk hb => ?_
             first_owed := TcpLayerTopRowSack.FirstOwed.of_none_out (by rw [hwf.send]; exact Nat.le_of_not_lt hnot_lt)
             sack_dups_le := fun _ => by rw [hwf.send_cold]; exact Nat.zero_le _
             sack_dups_idle := fun _ _ => by rw [hwf.send_cold] }
    · rw [hwf.sacked] at hrn
      obtain ⟨hlo, hhi⟩ := hsack.within rn hrn
      exact absurd (lt_of_le_of_lt (le_trans (Nat.le_succ _) (le_trans hlo hp1)) (lt_of_lt_of_le hp2 hhi)) hnot_lt
    · rw [hag, hent0, TcpLayerTopTimersTickRtoRmiLog.sackedBlocks_rtoBackoff] at hb
      cases hb
    · rw [hwf.sacked] at hrn
      obtain ⟨hlo, hhi⟩ := hsack.within rn hrn
      exact absurd (lt_of_le_of_lt (le_trans (Nat.le_succ _) (le_trans hlo hp1)) (lt_of_lt_of_le hp2 hhi)) hnot_lt
    · rw [hag, hent0, TcpLayerTopTimersTickRtoRmiLog.sackedBlocks_rtoBackoff] at hb
      cases hb
    · rw [hag, hent0, TcpLayerTopTimersTickRtoRmiLog.sackedBlocks_rtoBackoff] at hb
      cases hb

end UnifiedBranches

end TcpLayerTopTimersTickDeferredReceipt
