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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Arrive.DuePlus.Helpers
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Waiting
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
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
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Idle
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.R1.Tick
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Backoff.Rfc
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Stall
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery
open TcpLayerTopRowReads
open TcpLayerTopRowPath
open TcpLayerTopRowSack
open TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopAssembly
open TcpLayerTopFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersRtoRfc
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape
open TcpLayerTopTimersTickDeferredReceipt
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopDataArriveDueKeep
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

namespace TcpLayerTopDataArriveDuePlus

variable {cookieKey : Option TcpCookieKey}

section OpenDueTickPlus

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # TcpLayerTopDataArriveDuePlus: the deferred waiting RTO backoff keeping TcpTopInvPlus -/

/-- `RowRecords` across a waiting deferred RTO backoff on an open data row. -/
theorem rowRecords_open_deferred_backoff
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row rowI row1 marked : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    {rtt' : fictionet_core.rtt.Tcp} {deadline : U64}
    (hS : SlotInv laws config key cookieKey cs l now
      (row.reports.pending || s.reports_owed) (row.retrans.negative_advice_owed || s.advice_owed) at_ row)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (old : RowRecords (runsLaw laws) row inc)
    (hopen : IsOpenDataState row.state) (huna : row.send.una = row.send.max)
    (hsynSent : row.send.iss.val < row.send.max.val)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hle : row.now.val ≤ now.val) (hwf : WaitingRowFields row rowI row1 marked rtt' deadline now)
    (hfh1 : row1.retrans.first_handoff = .Deferred)
    (hus1 : row1.retrans.retry_since = row.retrans.retry_since)
    (hr1Count : row1.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (UInt32.ofNat row.send.una.val)) U8.max)
    (hestimate : (RttProofs.tcp row1.rtt).estimate = (RttProofs.tcp row.rtt).estimate)
    (hmss12 : row1.congestion.mss = row.congestion.mss)
    (hprobe_seen1 : row1.retrans.probe_seen = row.retrans.probe_seen)
    (hlast_send1 : row1.incarnation.last_send = row.incarnation.last_send)
    (hprobe_since1 : row1.retrans.probe_since = row.retrans.probe_since)
    (_hisn1 : row1.isn = row.isn) (armed : row.timers.retransmit ≠ seq.FAR)
    (hcount' : row1.retrans.retransmissions = rtoExpiryCount row)
    (hcount : (rtoExpiryCount row).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (UInt32.ofNat row.send.una.val)) U8.max)
    (hadv : row1.retrans.r1_advised = true ↔ row.retrans.r1_advised = true ∨ RtoR1Due row now)
    [noCookie : NoCookieKey cookieKey] :
    let entriesB := waitingBackoffEntries row now
    let inc' := Inc.appendOwn inc (entriesB.map Ev.entry)
    RowRecords (runsLaw laws) row1 inc' := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  dsimp only
  let na : Bool := @decide (RtoR1Due row now) (Classical.propDecidable _)
  let rep : Bool := na && !row.retrans.r1_advised &&
    (match row.settings.reports with | .On => true | .Off => false)
  let entriesB : List (Entry Msg) := waitingBackoffEntries row now
  have hwb : entriesB = rtoBackoffEntries now.val none false na rep := rfl
  let inc' := Inc.appendOwn inc (entriesB.map Ev.entry)
  have hft : HasFourTuple row.state := open_four hopen
  have hiss : row.send.iss.val ≤ row.send.una.val :=
    ((hS.slot_wf.connected hft)).iss_le_una
  have heo : earliestOutstanding inc.agreed inc.proto = none :=
    TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
  have hentries : entries inc'.log = entries inc.log ++ entriesB := by
    rw [appendOwn_entries, entries_map_entry]
  have hagreed : inc'.agreed = inc.agreed := appendOwn_agreed _ _
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = _
    rw [hentries, hwb, proj_backoff]
    rfl
  let esRest : List (Entry Msg) := backoffRest now.val none false na rep
  have hlog_cons : entries inc'.log = entries inc.log ++ .timerExpired now.val :: esRest := by
    rw [hentries, hwb]; exact congrArg (entries inc.log ++ ·) (rtoBackoffEntries_eq _ _ _ _ _)
  have hlog_app : entries inc'.log = (entries inc.log ++ [.timerExpired now.val]) ++ esRest := by
    rw [hlog_cons]; simp
  have hquiet : ∀ e ∈ esRest, TcpLayerTopRowRecovery.Quiet e :=
    fun _ he => quiet_of_restKind (restKind_of_mem he)
  have hst1 : row1.state = row.state := hwf.state
  have hopen1 : IsOpenDataState row1.state := hst1 ▸ hopen
  have hnotSs1 : row1.state ≠ .SynSent := isOpenDataState_ne_synSent hopen1
  have hnotSr1 : row1.state ≠ .SynReceived := isOpenDataState_ne_synReceived hopen1
  have hiss1 : row1.send.iss = row.send.iss := congrArg (·.iss) hwf.send
  have huna1 : row1.send.una = row.send.una := congrArg (·.una) hwf.send
  have hmax1 : row1.send.max = row.send.max := congrArg (·.max) hwf.send
  have hRec1 : RowRecovery row1 inc' :=
    TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by rw [hwf.send, huna]))
    { r1 := fun _ => by
        have notFast : row.congestion.recovery ≠ .Fast :=
          TcpLayerTopRowRecovery.not_fast_of_idle_row old.1 old.2.1.fast_una_le hft hsynSent
            (congrArg UScalar.val huna)
        have finite : row.retrans.retry_since.val < seq.FAR.val := by
          apply (TcpLayerTopTimersTickDeferredReceipt.u64_lt_far_iff _).mpr
          intro far
          exact armed (old.1.una_since_far hft (Or.inr hdef) far)
        have hna : na = TcpLayerTopTimersTickRtoCond.rtoR1Hit row now := by
          apply Bool.eq_iff_iff.mpr
          rw [TcpLayerTopTimersTickRtoCond.rtoR1Hit_iff]
          exact @decide_eq_true_iff _ (Classical.propDecidable _)
        obtain ⟨_, _, _, _, hpos0, _⟩ := (old.1.handoff_sync hft huna).1 hdef
        exact old.1.r1.rto_with (now := now) (cong := none) (cr := false) hm hft
          (isOpenDataState_ne_timeWait hopen) (fun _ => hft) (Or.inr hdef) hpos0 finite
          (by rw [hwf.send]) (by rw [hwf.send]) (by rw [hwf.send]) hwf.probe_answered
          hprobe_since1 (by rw [hwf.settings]) hcount' hcount hadv
          (fun _ => by rw [hwf.congestion, hwf.send]; exact ⟨Nat.le_refl _, notFast⟩) hagreed
          (by rw [hentries, hwb, TcpLayerTopRowRecovery.backoff_shape]) hna
          (fun hit fresh on => by
            rw [← hna] at hit
            simp only [rep, hit, fresh (cookieKey := none), on, Bool.not_false, Bool.and_self])
      iw_count := TcpLayerTopRowIwCount.IwCount.of_same old.1.iw_count (fun f => hst1 ▸ f)
        (by rw [hiss1]) (by rw [huna1]) (by rw [hmax1]) (congrArg (·.fin) hwf.send)
        (by rw [hwf.send_buffer]) hwf.cold_iw (by rw [hwf.send_cold]) (by rw [hwf.congestion])
        (by rw [hwf.congestion]) (by rw [hwf.congestion])
        (TcpLayerTopRowRecovery.iwLogKept_append_silent hagreed hlog_cons (fun e he => by
          rcases List.mem_cons.mp he with rfl | h
          · exact Or.inl rfl
          · exact (hquiet e h).silent))
        (fun t => by rw [← hst1]; exact t)
      lt_credit := fun f _ _ c => absurd (by
          rw [hwf.send_cold]
          exact hwf.marked_credit_zero (old.1.fast_gate (hwf.state ▸ f)).2.2.1) c
      newreno_sync := fun _ _ =>
        TcpLayerTopRowRecovery.newreno_sync_heldExpiry (t := now.val) old.1 old.2.1.fast_una_le
          hft hsynSent huna hdef heo huna1 hmax1 (by rw [hwf.congestion]) (by rw [hwf.congestion])
          hagreed hlog_cons hquiet
      limited_sync := fun _ _ _ _ => by
        rw [hagreed, hlog_app,
          append_quiet_of_snoc _ (limitedSent_snoc_quiet inc.agreed) _ _ hquiet,
          limitedSent_snoc_timer]
        exact Nat.zero_le _
      rto_sync := fun _ hsyn rp hrp => by
        rw [hagreed, hlog_app,
          append_quiet_of_snoc _ (rtoRecoveryPoint_snoc_quiet inc.agreed) _ _ hquiet,
          rtoRecoveryPoint_snoc_timer] at hrp
        have heo' : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := heo
        rw [heo'] at hrp; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrp
        -- nothing is outstanding, so no post-RTO RecoveryPoint stands (`rto_sync`)
        have h0 := old.1.rto_sync hft hsynSent rp hrp
        have hu := congrArg UScalar.val huna
        exfalso
        omega
      handoff_sync := fun _ _ => by
        obtain ⟨o, ho, hseq, htime, hpos, _⟩ := (old.1.handoff_sync hft huna).1 hdef
        have hpos1 : earliestRtoPosition inc.agreed (entries inc.log ++ [.timerExpired now.val]) =
            some (UInt32.ofNat row.send.una.val) := by
          rw [earliestRtoPosition_snoc_timer, hpos]
        obtain ⟨p1, _, p3⟩ := rto_append_quiet inc.agreed _ esRest hquiet _ hpos1
        have hdef1 : deferredRtoOrigin inc'.agreed (entries inc'.log) = some o := by
          rw [hagreed, hlog_app, append_quiet_of_snoc _ (deferredRtoOrigin_snoc_quiet inc.agreed) _ _ hquiet,
            deferredRtoOrigin_snoc_timer, ho]
        rw [hfh1]
        refine ⟨fun _ => ⟨o, hdef1, by rw [huna1]; exact hseq, by rw [hus1]; exact htime, ?_, ?_⟩,
          fun h => by cases h⟩
        · rw [hagreed, hlog_app, huna1, p1]
        · rw [hagreed, hlog_app, huna1, p3]; exact hr1Count
      syn_resent_timeout := fun hss => absurd hss hnotSs1
      karn_unsampled := TcpLayerTopRowRecovery.karnUnsampled_of_timeout hlog_app hquiet
      rto_est_sync := fun _ => by
        rw [hagreed, hentries, hwb, rtoAfter_backoff, rtoAfter_estimate_snoc_timer, hestimate]
        exact old.1.rto_est_sync hft
      last_send_sync := lastSendLe_of_same old.1.last_send_sync (fun _ => hft) hlast_send1 (by
        unfold lastTextSendAt
        simp only [show proj (entries inc'.log) = inc.proto from hproto]
        rfl)
      deferred_origin := fun _ =>
        { unheld_deferred := fun _ _ _ _ _ _ => hfh1
          flight_no_handoff := fun hfl => by
            rw [huna1, hmax1, huna] at hfl; exact absurd hfl (Nat.lt_irrefl _)
          non_live_no_handoff := fun hnl => by
            rw [hst1] at hnl
            exact absurd ((old.1.deferred_origin hft).non_live_no_handoff hnl) (by rw [hdef]; nofun)
          fin_acked_no_handoff := fun hfw => by
            rw [hst1] at hfw
            exact absurd ((old.1.deferred_origin hft).fin_acked_no_handoff hfw) (by rw [hdef]; nofun)
          syn_prefix_sync := by
            rw [hagreed, hlog_app]
            exact syn_prefix_sync_append_quiet inc.agreed _ _ hquiet
              (syn_prefix_sync_snoc_timer inc.agreed _ now.val (old.1.deferred_origin hft).syn_prefix_sync)
          idle_probe_sync := fun _ _ _ o ho => by
            rw [hagreed, hlog_app,
              append_quiet_of_snoc _ (deferredRtoOrigin_snoc_quiet inc.agreed) _ _ hquiet,
              deferredRtoOrigin_snoc_timer] at ho
            refine Or.inl ?_
            rw [hwf.send, hprobe_since1]
            exact (old.1.deferred_origin hft).probe hft huna hdef armed o ho
          idle_probe_far := (old.1.deferred_origin hft).idle_probe_far.of_send (fun _ => hft) hwf.send
            (by rw [hfh1, hdef]) hprobe_since1 }
      una_since_far := old.1.una_since_far.of_armed hft (Or.inr hdef) armed hus1
      fast_gate := by
        -- SND.NXT = SND.MAX at the held expiry (SND.UNA <= SND.NXT <= SND.MAX = SND.UNA)
        have hnext : row.send.next = row.send.max := by
          have hw := (hS.slot_wf.connected hft)
          have h1 := hw.una_le_next; have h2 := hw.next_le_max
          have hu := congrArg UScalar.val huna
          exact UScalar.eq_of_val_eq (by omega)
        exact TcpLayerTopRowRecovery.FastGate.of_not_fast
          (fun _ hn => absurd (by rw [hwf.send]; exact hnext) hn)
          (fun _ hs ho => by
            rw [hwf.congestion]
            exact (old.1.fast_gate hft).2.1 (by rw [hwf.state] at hs; exact hs)
              (by rw [hwf.agreed] at ho; exact ho))
          (fun _ hc => absurd (by
            rw [hwf.send_cold]
            exact hwf.marked_credit_zero (old.1.fast_gate hft).2.2.1) hc)
          (by
            rw [hwf.congestion]
            exact TcpLayerTopRowRecovery.not_fast_of_idle_row old.1 old.2.1.fast_una_le hft hsynSent
              (by rw [huna]))
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by rw [hagreed, hlog_app, TcpLayerTopRowRecovery.append_quiet_of_snoc _ (TcpLayerTopRowRecovery.dupAcks_snoc_quiet inc.agreed) _ _ hquiet, TcpLayerTopRowRecovery.dupAcks_snoc_timer_zero])
      resent_sync := old.1.resent_sync.timer_idle (fun _ => hft) hiss1 huna1 hmax1
        (by rw [hwf.send_cold]) (by rw [hwf.congestion]) (Nat.le_of_eq (by rw [huna])) heo hagreed
        hlog_cons hquiet
      spec_round := TcpLayerTopRowRecovery.specRound_of_rto hagreed hlog_cons hquiet }
  have hfinAck : FinAckOwed row1 := by
    intro _ _ fin1 neFar1
    rcases hwf.timers_ack_cases with hfar | hsame
    · exact absurd hfar neFar1
    · exact hwf.ack_owed_mono (old.2.1.fin_ack_owed hft (isOpenDataState_ne_timeWait hopen)
        (by rw [hwf.recv] at fin1; exact fin1) (hsame ▸ neFar1))
  have hag_stamps : row1.agreed.stamps = row.agreed.stamps := congrArg (·.stamps) hwf.agreed
  have hece1 : row1.ecn.ece_owed = row.ecn.ece_owed := by rw [hwf.ecn]
  have hReads1 : RowReads row1 inc' := by
    have hres1 : row1.incarnation.resend = row.incarnation.resend := hwf.resend
    refine TcpLayerTopRowReads.RowReads.frame old.2.1
      ([.keepAliveFrom, .keepAliveOwed, .ecnState, .retransState, .timersRetransmit, .rtt, .ackOwed,
        .timersAck, .offerTs, .congestion] ++ TcpLayerTopRowReads.unreadParts)
      (by
        parts_by [hwf.state, hwf.send, hwf.reopen, hwf.opened, hwf.probe_answered, hwf.keep_alive_ms,
          hwf.now, hle, hwf.congestion, hwf.agreed, hwf.send_cold, hwf.recv, hwf.recv_cold,
          hwf.send_buffer, hwf.probes_unanswered, hwf.last_ack_sent, hwf.settings, hwf.probe_at,
          TcpLayerUser.connSynTimestampOffer, hwf.early])
      [.ecnHold, .reducedUntil, .persist, .limitedCredit]
      (by xparts_by [hfh1, hdef, hwf.challenge, hprobe_seen1, _hisn1, hwf.send_cold, hece1, hres1, hwf.probe_at])
      (.challenge :: TcpLayerTopRowReads.RObs.protoGroups)
      (fun o ho => by
        rcases List.mem_cons.mp ho with rfl | ho
        · exact TcpLayerTopRowReads.RObs.challenge_of_append hagreed _ hentries
        · exact TcpLayerTopRowReads.RObs.kept_of_proto hagreed hproto o ho)
      TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) ?_
    reads_rest
    case iss_guard =>
      -- the receipt clears the hold and puts the marker at SND.MAX or ISS + 1
      exact TcpLayerTopRowReads.issGuard_of_waitingFirst (by rw [hwf.ecn])
        (by rw [hwf.ecn, hwf.send])
    case awaited_fresh =>
      exact awaitedFresh_of_not_synRecv hnotSr1
    case syn_sent =>
      exact fun hss => absurd hss hnotSs1
    case fin_ack_owed =>
      exact hfinAck
    case synack_ack =>
      exact synAckAck_of_step old.2.1.synack_ack hst1
        (fun h => by rw [hagreed, hproto] at h; exact h) hmax1 hiss1 hwf.ack_owed_mono huna1
        (congrArg (·.first_syn_ack) hwf.send_cold)
        (fun hs _ _ => absurd hs (isOpenDataState_ne_synReceived hopen))
    case seat_reads =>
      exact seatReads_of_state ⟨hnotSs1, hnotSr1⟩
    case rto_armed =>
      exact TcpLayerTopRowReads.rtoArmed_of_una_eq_max (by rw [huna1, hmax1]; exact huna)
    case syn_recv_unheld =>
      exact synRecvUnheld_of_state hnotSr1
    case syn_timers_quiet =>
      exact synTimersQuiet_of_state ⟨hnotSs1, hnotSr1⟩
    -- the held expiry writes only `recover` of the congestion state, to SND.UNA = SND.MAX
    case syn_recv_fresh =>
      exact fun hsr => absurd hsr hnotSr1
    case syn_recv_lost =>
      exact fun hsr => absurd hsr hnotSr1
    case syn_sent_timeout =>
      exact fun hss => absurd hss hnotSs1
    case fw1_syn_cong =>
      intro hs hu
      rw [hst1] at hs
      rw [hwf.send] at hu
      have old0 := old.2.1.fw1_syn_cong hs hu
      rw [hproto]
      exact ⟨{ mss_eq := by rw [hwf.congestion, hwf.agreed]; exact old0.1.mss_eq
               not_fast := by rw [hwf.congestion]; exact old0.1.not_fast
               prev_loss_zero := by rw [hwf.send_cold]; exact old0.1.prev_loss_zero
               iw_cap := by rw [hwf.congestion]; exact old0.1.iw_cap },
        by rw [hwf.congestion]; exact old0.2⟩
    case fast_una_le =>
      intro _ _
      rw [hwf.congestion, hwf.send]
    case cwnd_floor =>
      exact TcpLayerTopRowReads.cwndFloor_of_kept old.2.1.cwnd_floor (fun f => hst1 ▸ f)
        (by rw [hwf.congestion]) (by rw [hwf.congestion]) (by rw [hwf.congestion])
        (by rw [hwf.congestion]) (congrArg (·.una) hwf.send) (congrArg (·.iss) hwf.send)
        hwf.probe_at
    case cwnd_le_largest =>
      intro f
      rw [hwf.congestion]
      exact old.2.1.cwnd_le_largest (hst1 ▸ f)
    case mss_pos =>
      intro f
      rw [hwf.congestion]
      exact old.2.1.mss_pos (hst1 ▸ f)
    case timer_resend_cursor =>
      intro f ht
      rw [hwf.congestion] at ht
      rw [hres1, hwf.send, hwf.send_cold]
      exact old.2.1.timer_resend_cursor (hst1 ▸ f) ht
    -- SND.UNA = SND.MAX: fast recovery would have SND.UNA <= recover (`fast_una_le`) and
    -- recover + 1 <= SND.MAX (`newreno_sync`), so the row is not in fast recovery
    refine TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast ?_
    intro fast
    rw [hwf.congestion] at fast
    have hle := old.2.1.fast_una_le hft fast
    have hnr := old.1.newreno_sync hft hsynSent
    cases he : newRenoRecoveryEnd inc.agreed (entries inc.log) with
    | none => have := hnr.2 he; omega
    | some e =>
      have hu := congrArg UScalar.val huna
      rcases (hnr.1 e he).2.2 with h | ⟨_, _, hnf⟩
      · omega
      · exact hnf fast
  have hPath1 : RowPathCong row1 inc' :=
    old.2.2.1.of_append (RowPathCong.same_state hst1)
      (congrArg (·.network) hwf.ends)
      (by rw [hwf.send_cold]) hmss12 hag_stamps hentries
      (fun e he _ _ => by
        rw [hwb] at he
        rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
          exact ⟨(by intro h; cases h), (by intro h; cases h)⟩)
  have hSack1 : RowSackCong (runsLaw laws) row1 inc' :=
    rowSackCong_of_una_eq_max (first := TcpLayerTopRowSack.FirstOwed.of_none_out (by rw [hmax1, huna1]; have := congrArg UScalar.val huna; omega)) hS.slot_wf.sack_board huna (by rw [hwf.sacked])
      (fun _ => by
        rw [hagreed, hentries, hwb]
        exact TcpLayerTopTimersTickRtoRmiLog.sackedBlocks_rtoBackoff _ _ _ _ _ _ _)
  exact ⟨hRec1, hReads1, hPath1, hSack1⟩

end OpenDueTickPlus
end TcpLayerTopDataArriveDuePlus
