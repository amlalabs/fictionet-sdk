import FictionetLayerTcp
import RfcFormTcpReading
import TcpLayer.Lemmas.Cookie.NoRebuilt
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
import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Rto.Idle
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Backoff.Rfc
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Stall
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Waiting
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Frame.SmssLeSendMss

/-! # TcpLayerTopTimersTickDeferredReceipt: RowMatchesInc after a deferred backoff -/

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
  proj_timerCloseEntries endpointTraceUntimed_and_noPending_append_timer_close
  validTraceUntimed_snoc_closed)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRto (clearLimitedTransmit counted_clear r1Reached_clear rtoExpiryCount rtoExpiryCount_of_eligible)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit RtoR1Due)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit R1Marked TwDue tick_tail_stopped)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)
open TcpLayerTopTimersTickEcnShape (TickEcnRelease cong_clean_of_row ended_of_nextStart_listen)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred DeferredDeadlineDue backoffKept
  listen_sync_backoff ack_timer_unacked_backoff karn_sync_backoff)
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickDeferredReceipt

section UnifiedBranches
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}

theorem deferred_backoff_rmi     {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {l : List (CallsEv Msg)} {nm : Nat} {p}
    {row rowI row1 marked : conn.Conn Bf Rn} {inc : Inc Msg}
    {rtt' : fictionet_core.rtt.Tcp} {deadline now : U64}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (hbounds : HasFourTuple row.state → RowBounds row)
    (hcongClean : HasFourTuple row.state → established inc.agreed inc.proto = true →
      dupAcks inc.agreed (entries inc.log) = 0 ∧
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (hft : HasFourTuple row.state) (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hlim : row.send.max.val < seq.LIMIT.val)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hle : row.now.val ≤ now.val) (hpair : p = inc.pair)
    (hrec : RowRecovery row inc) (waits : TcpLayerTopTimersTickRow.WaitsAgree row inc)
    (horig : DeferredOriginFacts row inc)
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (htr0 : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt))
    (hno' : NoPendingEndpointObligations tcpEndpointConfig
      (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).agreed
      (entries (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).log)
      (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).start.isReopened
      ((Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).own.any Ev.isRebuilt))
    (hproto' : (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).proto = inc.proto)
    (hwf : WaitingRowFields row rowI row1 marked rtt' deadline now)
    (hrtoVal : rtt'.rto.val = min 60000 (2 * row.rtt.rto.val))
    (hssVal : rtt'.short_syn_timeout = (row.rtt.short_syn_timeout || decide (row.send.una = row.send.iss)))
    (keepFrom : row1.keep_alive_from = row.keep_alive_from) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ (waitingBackoffEntries row now).map (closeEv nm p)) nm row1
      (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)) := by
  let na : Bool := @decide (RtoR1Due row now) (Classical.propDecidable _)
  let rep : Bool := na && !row.retrans.r1_advised &&
    (match row.settings.reports with | .On => true | .Off => false)
  let entriesB : List (Entry Msg) := waitingBackoffEntries row now
  have hwb : (waitingBackoffEntries row now : List (Entry Msg)) = rtoBackoffEntries now.val none false na rep := rfl
  have hentriesB : entriesB = rtoBackoffEntries now.val none false na rep := rfl
  let inc' : Inc Msg := Inc.appendOwn inc (entriesB.map Ev.entry)
  have hkept : ∀ o ∈ waitingBackoffKept,
      o.Kept deviceMtu nm l inc (l ++ entriesB.map (closeEv nm inc.pair)) (entriesB.map Ev.entry) := by
    rw [hentriesB]
    exact waiting_backoff_log_kept nm l inc now.val none false na rep (by
      have h := hno'
      simp only [appendOwn_agreed, appendOwn_start, appendOwn_entries, entries_map_entry,
        hwb] at h
      exact_flag h)
  have onLog (f : Fld) (reads : ∀ o ∈ f.logReads, o ∈ waitingBackoffKept) :
      f.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ entriesB.map (closeEv nm inc.pair)) nm row inc' :=
    f.log_frame hm hbounds (fun o mem => hkept o (reads o mem)) (rowMatchesInc_field hm f)
  have hpartsSame := waiting_parts_same hwf hle
  rw [hpair]
  refine rowMatchesInc_frame hm hbounds waitingChangedParts hpartsSame waitingBackoffKept hkept ?_
  frame_rest
  case smss_le_send_mss =>
    exact TcpLayerTopFrame.smss_le_send_mss_of_mss hm.smss_le_send_mss (fun _ => hft) hwf.agreed
      (by simp only [hwf.congestion])
  case listen_sync => exact listen_sync_backoff hft hwf.state
  case syn_recv_listen_carried =>
    simp only [Fld.holds, hwf.state, hwf.opened, hwf.bound, hwf.ends,
      appendOwn_agreed, appendOwn_start, appendOwn_log]
    intro hsr hop
    have hph : phase inc.agreed inc.proto ≠ .start := by
      rw [hm.phase_eq]; simp [rowPhase, hsr]
    have hlc : listenCarried inc.agreed (inc.log ++ (waitingBackoffEntries row now).map Ev.entry) =
        listenCarried inc.agreed inc.log := by
      rw [hwb]
      exact listenCarried_append inc.agreed _ inc.log hph
        (fun _ member => backoff_listenQuiet _ member)
    have hawaits : awaitsAt nm (toHostLog (l ++ (waitingBackoffEntries row now).map (closeEv nm inc.pair))) =
        awaitsAt nm (toHostLog l) := by
      rw [toHostLog_append, toHostLog_closeEvs]
      apply awaitsAt_append_conns
      intro tag member
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 member
      rw [hwb] at he
      rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hm.syn_recv_listen_carried hsr hop
    refine ⟨s1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [hlc]
    · rwa [hlc]
    · rwa [hlc]
    · rwa [hawaits]
    · rwa [hlc]
    · intro Secret cfgOf secret net a h1 h2 h3
      rw [hlc]
      exact s7 Secret cfgOf secret net a h1 h2 h3
  case tw_una_max =>
    intro htw'; rw [hwf.state] at htw'; exact (hntw htw').elim
  case last_send_rto =>
    intro four _ y _ _ hout _
    have heo0 : earliestOutstanding inc.agreed inc.proto = none :=
      TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm (hwf.state ▸ four) hiss huna
    change outstanding (sndState inc.agreed inc'.proto) y = true at hout
    rw [hproto', not_outstanding_of_earliest_none inc.agreed inc.proto y heo0] at hout
    cases hout
  case cong_sync =>
    simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
      hwf.state, hwf.send, hwf.congestion, hwf.cc, hwf.send_cold, hwf.resend,
      hwf.agreed, hwf.ends, hwf.has_rx_ack_window, hwf.last_rx_ack_window]
    intro four hest
    have hest0 : established inc.agreed inc.proto = true := by
      change established inc.agreed inc'.proto = true at hest; rwa [hproto'] at hest
    obtain ⟨hdup0, hir0, hle0⟩ := hcongClean four hest0
    have prev := hm.cong_sync four hest0
    unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at prev ⊢
    simp only [appendOwn_agreed, appendOwn_entries, entries_map_entry, hwf.send, hwf.send_cold]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, _, _⟩ := prev
    have heo0 : earliestOutstanding inc.agreed inc.proto = none :=
      TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm four hiss huna
    have hdup' : dupAcks inc.agreed (entries inc.log ++ entriesB) = 0 := by
      rw [hentriesB]; exact dupAcks_backoff inc.agreed (entries inc.log) now.val none false na rep
    have hir' : inRecovery inc.agreed (entries inc.log ++ entriesB) = false := by
      rw [hentriesB]; exact inRecovery_backoff inc.agreed (entries inc.log) now.val none false na rep
    have hloss' : lossEpisode inc.agreed (entries inc.log ++ entriesB) =
        lossEpisode inc.agreed (entries inc.log) := by
      rw [hentriesB, lossEpisode_backoff inc.agreed (entries inc.log) now.val none false na rep]
      cases hp : lossEpisode inc.agreed (entries inc.log) with
      | mk fst snd => rw [hp] at hle0; dsimp only at hle0; subst hle0; simp [prevAfterTimeout, hp]
    have hrtorec' : rtoRecoveryPoint inc.agreed (entries inc.log ++ entriesB) =
        rtoRecoveryPoint inc.agreed (entries inc.log) := by
      rw [hentriesB, rtoRecoveryPoint_backoff inc.agreed (entries inc.log) now.val none false na rep]
      change (if (earliestOutstanding inc.agreed inc.proto).isSome then _ else _) = _
      rw [heo0]; rfl
    have hcongNow' : congestionNow (entries inc.log ++ entriesB) = congestionNow (entries inc.log) := by
      rw [hentriesB]; exact congestionNow_backoff (entries inc.log) now.val none false na rep
    refine ⟨(by rw [hcongNow']; exact c1), c2, c3,
      (by rw [hdup', ← hdup0]; exact c4), (by rw [hdup', ← hdup0]; exact c5),
      (by rw [hir', hloss', ← hir0]; exact c6), (by rw [hir', hloss', ← hir0]; exact c7),
      (fun ep hep => by rw [hloss', hle0] at hep; cases hep),
      (by
        -- a held expiry: RowRecovery.rto_sync puts a standing RecoveryPoint past SND.UNA = SND.MAX,
        -- so there is none
        rw [hrtorec', TcpLayerTopRowRecovery.rtoRecoveryPoint_none_of_idle hm hrec four hest0 hiss huna]
        exact ⟨fun h => absurd rfl h, fun _ h => by cases h⟩),
      (by change row.has_rx_ack_window = true ↔ ((rxs inc'.proto).filter _).isEmpty = false; rw [hproto']; exact c10),
      (by intro r hr; change ((rxs inc'.proto).filter _).getLast? = some r at hr; rw [hproto'] at hr; exact c11 r hr),
      (by rw [hloss']; exact c12),
      (fun _ _ _ _ _ _ y hy1 hy2 _ _ => by rw [huna] at hy1; omega),
      rowRepairHistory_after_timer (entries inc.log)
        (TcpLayerTopTimersTickRtoRmiLog.backoffRest now.val none false na rep) now.val
        (by rw [appendOwn_entries, entries_map_entry, hwb];
            exact congrArg _ (rtoBackoffEntries_eq now.val none false na rep))
        (fun e he x m h => by
          subst h
          rcases restKind_of_mem he with ⟨_, h⟩ | h | h | h <;> cases h)⟩
  case cubic_sync =>
    intro _ _ active
    have cubic : row1.cc.cubic = row.cc.cubic := congrArg (·.cubic) hwf.cc
    rw [cubic] at active
    have old := hm.cubic_sync hft hntw active
    have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
      TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
    have logEq : cubicCaBounds inc.agreed (entries inc.log ++ waitingBackoffEntries row now) =
        cubicCaBounds inc.agreed (entries inc.log) := by
      rw [hwb]
      exact TcpLayerTopTimersTickRtoRmiLog.cubicCaBounds_quiet_backoff _ _ _ _ _
        (by rw [heo]; rfl)
    rw [show inc'.proto = inc.proto from hproto', appendOwn_agreed, appendOwn_entries,
      entries_map_entry, logEq, hwf.settings, hwf.congestion, hwf.send, cubic]
    exact old
  case ecn_sync =>
    simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
      hwf.state, hwf.agreed, hwf.ecn, hwf.send]
    intro four
    obtain ⟨e1, e2, e3, e4, e5, e6, _, _, _, _, _⟩ := hm.ecn_sync four
    have markerBound := TcpLayerTier1.waitingFirstReducedUntil_le_ceiling
      row.send (decide (row.send.una = row.send.iss))
    have hprotoEq : (Inc.appendOwn inc (List.map Ev.entry (waitingBackoffEntries row now))).proto = inc.proto := hproto'
    rw [hprotoEq]
    refine ⟨e1, e2, e3, e4, e5, e6,
      fun _ => by rw [hwb]; exact reducedThisWindow_backoff inc.agreed (entries inc.log) now.val none false na rep,
      ?_, by
        rw [hwb]
        exact reductionWindow_at_sent
          ((lastReductionOffset_backoff _ _ _ _ _ _ _).trans
            (congrArg some (sentNew_backoff _ _ _ _ _ _ _).symm)) markerBound
          (waitingBackoff_marker_covers row hiss (by rw [huna]) hlim)⟩
    intro _ i x m hi _ _ _ _ _ _ _ hnoTe
    have hilt : i < (entries inc.log).length := by
      by_contra hge
      have hmem' : Entry.received x m ∈ entriesB := by
        have := List.getElem?_append_right (Nat.not_lt.mp hge) (l₁ := entries inc.log) (l₂ := entriesB)
        rw [this] at hi; exact List.mem_of_getElem? hi
      rw [hentriesB] at hmem'
      rcases mem_backoff hmem' with h0 | ⟨_, h0⟩ | h0 | h0 | h0 <;> cases h0
    have hne := hnoTe (entries inc.log).length hilt
      (by rw [List.length_append, hwb, rtoBackoffEntries_eq]; simp)
      (.timerExpired now.val)
      (by rw [List.getElem?_append_right (le_refl _), Nat.sub_self, hwb, rtoBackoffEntries_eq]; rfl)
    simp [Entry.ecnHoldExpiry?] at hne
  case owed_sync =>
    simp only [Fld.holds, hwf.state, hwf.send, hwf.recv]
    intro four r0 hr0
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq] at hr0
    rcases hm.owed_sync four r0 hr0 with ⟨n, rfl, ha, hle'⟩ | ⟨rfl, ha, next, una, none, iss⟩ | ⟨rfl, hnx⟩
    · exact Or.inl ⟨n, rfl, hwf.ack_owed_mono ha, hle'⟩
    · exact Or.inr (Or.inl ⟨rfl, hwf.ack_owed_mono ha, next, una, hwf.resend.trans none, iss⟩)
    · exact Or.inr (Or.inr ⟨rfl, hnx⟩)
  case alive_sync =>
    simpa only [Fld.holds, hwf.state, hwf.send, hwf.probe_answered, hwf.idle, hwf.probes_unanswered,
      hwf.last_heard, hwf.last_keep_alive, keepFrom] using onLog .alive_sync (by decide)
  case ka_owed_rxs_due =>
    intro live owed _ probes r hr
    change r ∈ (rxs inc'.proto).filter (fun r => r.d.action == .process) at hr
    rw [show inc'.proto = inc.proto from hproto'] at hr
    exact hwf.ka_owed_rxs_due hm live owed probes r hr
  case ack_allowance_sync =>
    simp only [Fld.holds, OfferOpens, hwf.state, hwf.agreed, hwf.recv, hwf.recv_cold, hwf.recv_buffer]
    intro four hns
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq]
    obtain ⟨a1, a2, a3⟩ := hm.ack_allowance_sync four hns
    refine ⟨a1, a2, fun ha => ?_⟩
    rcases hwf.ack_owed_imp ha with ho | hf
    · exact a3 ho
    · exact Or.inl (le_trans (hm.ack_timer_unacked four hns hf) a1)
  case ack_owed_read =>
    simp only [Fld.holds, hwf.state]
    intro four hns ha h0 hno
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq] at h0 hno
    rcases hwf.ack_owed_imp ha with ho | hf
    · show ReadSinceAck (entries (Inc.appendOwn inc (entriesB.map Ev.entry)).log)
      rw [appendOwn_entries, entries_map_entry]
      exact readSinceAck_append
        (by rw [hentriesB]; exact TcpLayerTopTimersRtoRfc.rtoBackoffEntries_noAckSend _ _ _ _ _)
        (hm.ack_owed_read four hns ho h0 hno)
    · have h1 := hm.ack_timer_unacked four hns hf
      have h2 := (hm.ack_allowance_sync four hns).1
      have h0' : (ackAllowance inc.agreed inc.proto).1 = 0 := h0
      omega
  case ack_timer_unacked =>
    exact ack_timer_unacked_backoff hm hwf.state
      (show row1.recv.unacknowledged = row.recv.unacknowledged by rw [hwf.recv])
      hwf.timers_ack_cases
  case tw_retransmit_clear =>
    intro htw'; rw [hwf.state] at htw'; exact (hntw htw').elim
  case retrans_sync =>
    intro _ hlt; rw [hwf.send, huna] at hlt; exact (Nat.lt_irrefl _ hlt).elim
  case window_probe_sync =>
    simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry]
    have old := hm.window_probe_sync
    have still : TcpEffect.probing row1 = TcpEffect.probing row :=
      TcpEffect.probing_frame hwf.send (congrArg (·.len) hwf.send_buffer)
    cases put : probePutOff inc.agreed (entries inc.log) with
    | true =>
      obtain ⟨probing, shut⟩ := TcpLayerTopRowRecovery.probing_of_put_off waits hntw put
      rw [waitingBackoffEntries_eq]
      refine old.expired (.inr ⟨rfl, put⟩) (TcpEffect.zeroWindow_of_probing probing) huna.symm ⟨hft, hntw⟩ shut
        (TcpLayerTopRowRecovery.reportsOn_of_row hm) (fun _ _ => ⟨fun _ => still.trans probing, ?_⟩) still
        hwf.probe_ms hwf.first_handoff hwf.probe_since (hwf.retransmissions.trans (counted_clear row).symm)
        hwf.probe_owed.symm.trans fun told => ?_
      · rw [hwf.probe_ms, hwf.first_handoff]
        exact (old.asks hft hntw).handoff
      · exact (Bool.or_eq_true _ _).mpr ((hwf.r1_advised told).imp_left (r1Reached_clear row).mpr)
    | false =>
      rw [hwb]
      have moved := windowProbes_append_backoff now.val none false na rep put old
      refine ⟨fun _ _ => ?_, fun _ _ probed => moved.asked hft hntw (hwf.probe_ms ▸ probed),
        fun _ _ => moved.told hft hntw, fun four up shut => ?_,
        fun _ _ next => moved.next hft hntw (hwf.probe_owed.symm.trans next)⟩
      · refine ⟨?_, by rw [hwf.probe_ms, hwf.first_handoff]; exact (old.asks hft hntw).handoff⟩
        rw [Probes, hwf.probe_ms, hwf.probe_owed, still]
        exact (old.asks hft hntw).probing
      · -- The count of the probes has not begun, so the row counts nothing.
        have before : Shut inc.agreed (entries inc.log) := by
          rwa [Shut, ← hwb, ← entries_map_entry (waitingBackoffEntries row now), ← appendOwn_entries,
            show proj (entries (Inc.appendOwn inc _).log) = proj (entries inc.log) from hproto'] at shut
        have far : row.retrans.probe_since = seq.FAR := by_contra fun begun =>
          nomatch put.symm.trans (hrec.put_off_of_begun old waits hft hntw before hdef begun)
        have acked : row.send.una ≠ row.send.iss := fun same => by
          have unacked := (synAcked_false_iff_una_eq_iss hm hft hiss huna htr0).mpr same
          simp [Shut, zeroWindowRegime, show (sndState inc.agreed (proj (entries inc.log))).synAcked = false from unacked]
            at before
        have zero := (zeroWindowRegime_iff_window_zero hm hft hntw hiss (congrArg UScalar.val huna).le acked).mp before.1
        have count : rtoExpiryCount row = row.retrans.retransmissions := by
          simp [rtoExpiryCount, acked, zero, far]
        refine (moved.row_frame (fun _ _ => ⟨hft, hntw⟩) ?_ still fun told => ?_).stall four up shut
        · simp only [probeFields, hwf.probe_ms, hwf.probe_since, hwf.retransmissions, count, hwf.first_handoff,
            hwf.probe_owed]
        · refine (hwf.r1_advised told).resolve_left fun due => ?_
          have := due.1
          simp [acked, zero, far] at this
  case rto_sync =>
    rw [hwb]
    exact deferred_rto_sync_backoff hm hwf.state hiss huna hdef hrec horig htr0
      (by rw [hwf.rtt, hrtoVal]) (by rw [hwf.rtt, hssVal]) na rep
  case retrans_timer_ge_lastSend =>
    intro _ _ hlt; rw [hwf.send, huna] at hlt; exact (Nat.lt_irrefl _ hlt).elim
  case karn_sync =>
    simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
      hwf.state, hwf.send, hwf.agreed, hwf.karn]
    intro four
    obtain ⟨k1, _⟩ := hm.karn_sync four
    refine ⟨(fun ha => by obtain ⟨a1, a2, _⟩ := k1 ha; rw [huna] at a1; omega),
      (fun _ _ _ _ _ _ _ _ _ _ _ hy1 hy2 _ => by rw [huna] at hy1; omega)⟩
  case stream_closed =>
    show StreamClosed deviceMtu (network (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).pair)
      inc.agreed (entries (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).log)
    rw [appendOwn_entries, entries_map_entry, appendOwn_pair, hwb]
    -- nothing outstanding (SND.UNA = SND.MAX): the expiry is no `tim` / `cwndTim` trigger
    have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
      TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
    exact hm.stream_closed.backoff (by intro h; cases h)
      (fun _ _ hne => absurd heo hne) (fun _ _ hne => absurd heo hne)
  case invalid_ack_sync =>
    simp only [Fld.holds, appendOwn_agreed, hwf.state, hwf.recv_cold]
    intro four rb k
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq]
    exact hm.invalid_ack_sync four rb k

end UnifiedBranches

end TcpLayerTopTimersTickDeferredReceipt
