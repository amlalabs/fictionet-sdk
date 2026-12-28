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
import TcpLayer.Lemmas.Timers.Rto.Whole
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Tick.Trace.RtoAfterTickRtoLive
import TcpLayer.Lemmas.Row.DeferredOrigin.Native
import TcpLayer.Lemmas.Row.Recovery.Base.RetryDeferred
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Row.Recovery.ProbeTimer
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Due
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.R2
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Stall
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiryEntries
import TcpLayer.Lemmas.Timers.Tick.Probe.NotR2
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # TcpLayerTopTimersTickDeferredReceipt: the backoff entries and rto_sync of a deferred handoff -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose idleKept_fields ne_closed_of_ft
  ne_listen_of_ft)
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond timerCloseEntries
  proj_timerCloseEntries endpointTraceUntimed_and_noPending_append_timer_close
  validTraceUntimed_snoc_closed)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount rtoExpiryCount_of_eligible)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit RtoR1Due)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit R1Marked TwDue tick_tail_stopped)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)
open TcpLayerTopTimersTickEcnRfc (ecn_pacing_deadline)
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickDeferredReceipt

/-- A deferred backoff with no congestion event keeps an already armed closing deadline. -/
theorem orphanDeadlineStep_backoff {B E : Type} {row next : conn.Conn B E}
    {inc extended : Inc Msg} {t : Nat} {advice report : Bool}
    (logEq : entries extended.log = entries inc.log ++ rtoBackoffEntries t none false advice report)
    (agreed : extended.agreed = inc.agreed) (state : next.state = row.state)
    (owner : next.orphaned = row.orphaned) (timer : next.timers.time_wait = row.timers.time_wait)
    (marker : next.tw_at_far = row.tw_at_far) : OrphanDeadlineStep row next inc extended := by
  intro old released waiting
  have quiet : proj (rtoBackoffEntries t none false advice report : List (Entry Msg)) = [] := by
    change _ = proj ([] : List (Entry Msg))
    simpa only [List.nil_append, Bool.false_eq_true, ↓reduceIte] using
      TcpLayerTopTimersRtoRfc.proj_rtoBackoffEntries ([] : List (Entry Msg)) t none false advice report
  rw [rtoBackoffEntries_eq] at logEq quiet
  exact TcpLayerTopTimersTickCloseRow.OrphanDeadlineMatches.append_quiet
    (old (owner ▸ released) (state ▸ waiting)) logEq agreed rfl quiet timer marker


section DeferredRfc
variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- `TimerAuxCond .timerExpired` and full `Inc.Ok` / `NoPendingEndpointObligations` /
`proto` preservation for `waitingBackoffEntries` on any waiting deferred handoff
below R2. -/
theorem deferred_backoff_ok {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hr2s : row.retrans.r2_syn_ms = conn.r2SynMs)
    (hrec : RowRecovery row inc) (waits : TcpLayerTopTimersTickRow.WaitsAgree row inc)
    (horig : DeferredOriginFacts row inc)
    (hretry_le : row.retrans.retry_since.val ≤ now.val)
    (hprobe_le : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (unexpired : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false)
    (hnoR2 : ¬ RtoR2Hit row now)
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (hok : inc.Ok cfgOf secret 0 tcpEndpointConfig offer handed)
    (htimes : ∀ ev ∈ inc.log, ∀ t, ev.time = some t → t ≤ now.val)
    (armed : row.timers.retransmit ≠ seq.FAR) :
    let es := waitingBackoffEntries row now
    let after := Inc.appendOwn inc (es.map Ev.entry)
    after.Ok cfgOf secret 0 tcpEndpointConfig offer handed ∧
    NoPendingEndpointObligations tcpEndpointConfig after.agreed (entries after.log)
      after.start.isReopened (after.own.any Ev.isRebuilt) ∧
    after.proto = inc.proto := by
  dsimp only
  obtain ⟨net, hnet, hown, htr⟩ := hok
  have hece := ecn_pacing_deadline hrm hft hntw ⟨hret, (u64_lt_far_iff _).mpr armed⟩
  obtain ⟨_, hpos, _, _, hcntAfter⟩ :=
    deferred_rtoStallSince_and_count (now := now) hrm hft hntw hiss huna hdef hrec horig htr armed
  obtain ⟨hth1, _⟩ := deferred_thresholds_of_row hrm hft hiss huna hdef horig htr
  have times := TcpLayerTopTimersTickEcnRfc.entries_time_le htimes
  have stall (shut : Shut inc.agreed (entries inc.log)) := hrm.window_probe_sync.stall hft hntw shut
  have hcond (net : Network) :
      TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log) now.val .timerExpired := by
    refine ⟨unexpired, ?_, ?_, fun put => ?_, waits.expiry armed _ times hret⟩
    · intro y hy r2 hr2Th hr2Reach
      obtain rfl := Option.some.inj (hy.symm.trans hpos)
      exact (hnoR2 ((deferred_r2_iff hrm hft hntw hiss huna hdef hr2s hrec horig htr
        hretry_le hprobe_le armed).mp ⟨r2, hr2Th, hr2Reach⟩)).elim
    · intro i x m _ hi ha heceF hmay hred c hc hcw hno
      exact hece i x m hi ha heceF hmay hred c hc hcw
        (fun j hj1 hj2 e' he' => by cases e' <;> exact hno j hj1 hj2 _ he')
    · obtain ⟨probing, shut⟩ := TcpLayerTopRowRecovery.probing_of_put_off waits hntw put
      obtain ⟨el, elapsed, due⟩ := r2Due_iff row now
      exact TcpLayerTopTimersTickProbe.notR2_of_row (.inr ⟨rfl, put⟩) (stall shut)
        (TcpEffect.zeroWindow_of_probing probing) huna.symm hrm.settings_sync.2.2.1
        ⟨el, elapsed, Bool.eq_false_iff.mpr (hnoR2 ∘ due.mp)⟩
  have hproto : (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).proto = inc.proto := by
    change proj (entries (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).log) = inc.proto
    rw [appendOwn_entries, entries_map_entry]
    exact TcpLayerTopTimersRtoRfc.proj_rtoBackoffEntries _ _ _ _ _ _
  cases put : probePutOff inc.agreed (entries inc.log) with
  | true =>
    obtain ⟨probing, shut⟩ := TcpLayerTopRowRecovery.probing_of_put_off waits hntw put
    have logged := TcpLayerTopTimersTickProbe.expiryEntries_ok (.inr ⟨rfl, put⟩)
      (.of_snoc .timerExpired (.inl rfl) ⟨net, hnet, hown, htr⟩ hrm.no_pending_obl times nofun hcond)
      ((waits.window hntw).trans probing) (stall shut) (TcpEffect.zeroWindow_of_probing probing) huna.symm
    rw [← waitingBackoffEntries_eq] at logged
    exact ⟨logged.ok, logged.pending, hproto⟩
  | false =>
  have hr1Cond : (@decide (RtoR1Due row now) (Classical.propDecidable _) &&
      !row.retrans.r1_advised &&
      match row.settings.reports with | .On => true | .Off => false) = true →
      ∃ y n, earliestRtoPosition inc.agreed (entries inc.log) = some y ∧
        (thresholds tcpEndpointConfig inc.agreed (entries inc.log) y).1 = .timeouts n ∧
        n ≤ retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val]) y ∧
        probesAnswered inc.agreed inc.proto = false := by
    intro hrep
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrep
    have hr1 : RtoR1Due row now := hrep.1.1
    have hge3 : 3 ≤ retransmissionTimeouts inc.agreed
        (entries inc.log ++ [.timerExpired now.val]) (UInt32.ofNat row.send.una.val) := by
      have hr1v : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
      have h3 := hr1.2.1
      rw [hr1v, hcntAfter] at h3
      exact h3.trans (Nat.min_le_left _ _)
    have hnoPa := probesAnswered_false_of_open hrm hft hntw fun shut => by
      have begun : row.retrans.probe_since ≠ seq.FAR := (u64_lt_far_iff _).mp (by simpa [shut] using hr1.1)
      exact nomatch put.symm.trans (hrec.put_off_of_begun hrm.window_probe_sync waits hft hntw
        (TcpLayerTopRowRecovery.shut_of_zeroWindow hrm hft hntw hiss huna shut.1 shut.2) hdef begun)
    exact ⟨UInt32.ofNat row.send.una.val, 3, hpos, hth1, hge3, hnoPa⟩
  obtain ⟨htr', hno', _⟩ := TcpLayerTopTimersRtoRfc.rto_backoff_burst_rfc cfgOf secret net 0
    tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened now.val none false
    (@decide (RtoR1Due row now) (Classical.propDecidable _))
    (@decide (RtoR1Due row now) (Classical.propDecidable _) && !row.retrans.r1_advised &&
      match row.settings.reports with | .On => true | .Off => false)
    htr hrm.no_pending_obl times
    (fun h => by cases h) (hcond net) (fun _ h => by cases h) hr1Cond
  have hlog : entries (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).log =
      entries inc.log ++ waitingBackoffEntries row now := by
    rw [appendOwn_entries, entries_map_entry]
  refine ⟨⟨net, hnet, ?_, ?_⟩, ?_, ?_⟩
  · intro ev hev
    change ev ∈ inc.own ++ (waitingBackoffEntries row now).map Ev.entry at hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact hown ev h1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
      rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> trivial
  · rw [hlog]; exact htr'.cookie_eq (TcpLayerCookie.any_isRebuilt_append fun e member => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; rfl).symm
  · rw [hlog]; exact (by exact_flag hno')
  · exact hproto

/-- `rto_sync` after `backoff_waiting_first` on a waiting deferred handoff. -/
theorem deferred_rto_sync_backoff {l l' : List (CallsEv Msg)} {nm : Nat}
    {r row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (hstate : row.state = r.state)
    (hiss : r.send.iss.val ≤ r.send.una.val) (huna : r.send.una = r.send.max)
    (hdef : r.retrans.first_handoff = .Deferred)
    (hrec : RowRecovery r inc) (horig : DeferredOriginFacts r inc)
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt))
    (hrto : row.rtt.rto.val = min 60000 (2 * r.rtt.rto.val))
    (hsyn : row.rtt.short_syn_timeout = (r.rtt.short_syn_timeout || decide (r.send.una = r.send.iss)))
    (na rep : Bool) :
    Fld.rto_sync.holds deviceMtu lwB lwE l' nm row
      (Inc.appendOwn inc ((rtoBackoffEntries now.val none false na rep).map Ev.entry)) := by
  simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry, rtoAfter_backoff,
    wholeRto_backoff,
    hstate]
  intro four
  obtain ⟨hpos, _, _⟩ := hrec.retryDeferred four huna hdef
  obtain ⟨o, ho, _, _, hosyn, _⟩ := horig.origin_shape four huna hdef
  have hsynIff := synAcked_false_iff_una_eq_iss hrm four hiss huna htr
  have hepos : (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true := by
    rw [hpos]; rfl
  have hawaitEq : (awaitingSynAck inc.agreed (proj (entries inc.log)) ||
      (deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn)) =
      decide (r.send.una = r.send.iss) := by
    rw [ho, Option.any_some, hosyn]
    by_cases heq : r.send.una = r.send.iss
    · simp [heq]
    · have hack : (sndState inc.agreed inc.proto).synAcked = true := by
        cases ha : (sndState inc.agreed inc.proto).synAcked with
        | false => exact (heq (hsynIff.mp ha)).elim
        | true => rfl
      change (awaitingSynAck inc.agreed inc.proto || decide (r.send.una = r.send.iss)) = _
      simp [awaitingSynAck, heq, hack]
  obtain ⟨hrto0, hss0, whole0⟩ := hrm.rto_sync four
  have expired := TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_timerExpired tcpEndpointConfig.rto
    inc.agreed (entries inc.log) now.val hepos
  rw [← and_assoc]
  refine ⟨?_, TcpLayerRtoWhole.below_of_backoff (cap := 60000) rfl
    (by rw [expired]; exact Nat.lt_succ_self _) whole0 (by rw [hrto]; push_cast; rfl)⟩
  rw [expired, hawaitEq]
  have hcap : tcpEndpointConfig.rto.cap = some 60000 := rfl
  rw [hcap]
  dsimp only
  constructor
  · rw [hrto]; push_cast; exact min_le_min (le_refl _) (by linarith)
  · rw [hsyn, hss0]
    by_cases heq : r.send.una = r.send.iss
    · have hnoAck : (sndState inc.agreed (proj (entries inc.log))).synAcked = false :=
        hsynIff.mpr heq
      have hsamples : RttSamplesOk inc.agreed (entries inc.log) :=
        htr.2.2.2.2.2.2.2.2.1
      have hnoRtt := TcpLayerTopTimersTickRto.no_rtt_before_syn_ack inc.agreed (entries inc.log)
        hsamples hnoAck
      rcases TcpLayerTopTimersTickRto.rtoAfter_short_syn_or_initial tcpEndpointConfig.rto
          inc.agreed (entries inc.log) (by decide) hnoRtt hnoAck
          (horig.deferred_syn_prefix four heq) with hshort | hsame
      · simp [hshort, heq]
      · have hlt : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto < 3000 := by
          rw [hsame]; decide
        simp [heq, hlt]
    · simp [heq]

end DeferredRfc

#print axioms deferred_backoff_ok

#print axioms deferred_rto_sync_backoff

end TcpLayerTopTimersTickDeferredReceipt
