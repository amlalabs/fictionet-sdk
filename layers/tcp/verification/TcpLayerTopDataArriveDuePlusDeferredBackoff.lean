import TcpLayerTopRowRecoveryR1Tick
import TcpLayerStepClock
import TcpLayerTopTimersProgressWrap
import TcpLayerTopRowRecoveryFrame
import TcpLayerTopRowRecoveryFastGateIdle
import TcpLayerTopCloseArriveDeferredControl
import TcpLayerTopDataArriveQuietInputs
import TcpLayerTopDataArriveDueClose
import TcpLayerTopDataCloseDueCompose
import TcpLayerTopCloseArriveOpenDueClose
import TcpLayerTopTimersTickResidual
import TcpLayerTopTimersTickHeldFuture
import TcpLayerTopHandshakeSynSentDuePlus
import TcpLayerTopTimersTickRelCalm
import TcpLayerTopTimersTickEcnRel
import TcpLayerTopTimersTickEcnShape
import TcpLayerTopTimersTickDeferredReceiptBackoffRfc
import TcpLayerTopTimersTickDeferredReceiptKeep
import TcpLayerTopTimersTickDeferredReceiptBackoffRecords
import TcpLayerTopTimersTickRtoOk
import TcpLayerTopTimersTickRtoShape
import TcpLayerTopTimersTickCloseIdle
import TcpLayerTopTimersTickCloseR2
import TcpLayerTopRowsInvPlusTimers
import TcpLayerTopRowsInvPlusClose
import TcpLayerTopRowSack
import TcpLayerTopRowPath
import TcpLayerTopRowReads
import TcpLayerTopRowRecovery
import TcpLayerTopDataArriveDuePlusWaiting

/-! # TcpLayerTopDataArriveDuePlus: the deferred waiting RTO backoff keeping TcpTopInvPlus -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopRowRecovery
open TcpLayerTopRowReads
open TcpLayerTopRowPath
open TcpLayerTopRowSack
open TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCalmTail
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopAssembly
open TcpLayerTopFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersRtoRfc
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape
open TcpLayerTopTimersTickEcnRel
open TcpLayerTopTimersTickHeldFuture
open TcpLayerTopTimersTickDeferredReceipt
open TcpLayerTopTimersTickResidual
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopCloseArriveCommon
open TcpLayerTopDataArriveDueClose
open TcpLayerTopDataArriveDueKeep
open TcpLayerTopDataCloseDueCompose
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopCloseArriveDeferredControl
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

namespace TcpLayerTopDataArriveDuePlus

section OpenDueTickPlus
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `RowRecords` across a waiting deferred RTO backoff on an open data row. -/
private theorem rowRecords_open_deferred_backoff
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row rowI row1 marked : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    {rtt' : fictionet_core.rtt.Tcp} {deadline : U64}
    (hS : SlotInv laws config key cs l now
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
    (hadv : row1.retrans.r1_advised = true ↔ row.retrans.r1_advised = true ∨ RtoR1Due row now) :
    let entriesB := waitingBackoffEntries row now
    let inc' := Inc.appendOwn inc (entriesB.map Ev.entry)
    RowRecords (runsLaw laws) row1 inc' := by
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
            simp only [rep, hit, fresh, on, Bool.not_false, Bool.and_self])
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
            exact (old.1.deferred_origin hft).probe hft huna hdef armed o ho }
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
          TcpLayerUser.connSynTimestampOffer])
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
        by rw [hwf.congestion, hwf.send]; exact old0.2⟩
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

/-- Unified waiting deferred RTO backoff (`unheld` or `heldExpiry` with `¬ RtoR2Hit`)
on an open data row, preserving `TcpTopInvPlus`. -/
theorem deferred_backoff_step_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto row1 : conn.Conn Bf Rn}
    {after : Tcp M Bf Rn Rw Ow} {ack : Bool} {ackAt persist wake : U64} {closed : Bool}
    {inc : Inc Msg} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hopen : IsOpenDataState row.state)
    (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hlast : (cs (slotRecordId at_ row)).getLast? = some inc)
    (hnoR2 : ¬ RtoR2Hit row s.clock)
    (hdue : row.timers.wake.val ≤ s.clock.val ∧ row.timers.wake.val < seq.FAR.val)
    (hret : row.timers.retransmit.val ≤ s.clock.val)
    (hdispatch : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.clock row1)
    (hready : DeferredReady row rowI ready s.clock)
    (hecnReady : ∀ reduced : U64, { ready.ecn with reduced_until := reduced } =
      { row.ecn with timer_hold := false, reduced_until := reduced })
    (hrtoRun : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ready s.clock = ok rowRto)
    (hack : if rowRto.timers.ack.val ≤ s.clock.val ∧ rowRto.timers.ack.val < seq.FAR.val
      then ack = true ∧ ackAt = seq.FAR else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack)
    (hpers : persist = seq.FAR ∨ persist = rowRto.timers.persist)
    (hwake : wake.val = min rowRto.timers.retransmit.val
      (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))))
    (hrow1Eq : row1 = { rowRto with
      incarnation.ack_owed := ack,
      incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } })
    (htick : Tcp.tick_row_for_take mem s at_ s.clock = ok (closed, after))
    (hretFar : row.timers.retransmit.val < seq.FAR.val) :
    closed = false ∧
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row s.clock false after ∧
    SlotSome mem after at_ row1 ∧
    row1.state = row.state ∧
    ∃ events cs',
      (tcpHostForm config.receive_bytes key).At s.clock.val events ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes key).Own e) ∧
      OnTime (tcpHostForm config.receive_bytes key) l events s.clock.val s.clock.val ∧
      TcpTopInvPlus mem laws config key after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' ∧
      RowsInvPlus mem laws config key after cs' (l ++ events) ∧
      NotBeforeInv mem laws after cs' (l ++ events) ∧
      DueInv mem laws after cs' (l ++ events) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) := by
  set clk : U64 := s.clock
  have hnow : s.clock = clk := rfl
  have hRows := hRowsPlus.1
  have hRecs := hRowsPlus.2
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  have hft : HasFourTuple row.state := open_four hopen
  have hntw : row.state ≠ .TimeWait := isOpenDataState_ne_timeWait hopen
  have hlive : row.state ≠ .Closed := ne_closed_of_ft hft
  have horig : DeferredOriginFacts row inc :=
    TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus hR hRowsPlus hslot hlast
  have armed : row.timers.retransmit ≠ seq.FAR := fun h0 => by
    rw [h0] at hretFar; exact Nat.lt_irrefl _ hretFar
  have hrec : RowRecovery row inc := hRowsPlus.recovery hslot hlast
  obtain ⟨_, _, _, _, _, _, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hready.idle
  have hnoR2R : ¬ RtoR2Hit ready clk := by
    intro hit
    apply hnoR2
    unfold RtoR2Hit at hit ⊢
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] at hit <;> exact hit
  have ⟨_, _, _, _, _, _, _, _, _, _, hkaMs, hutMs, hidleOff, _, _, hF⟩ := hS.slot_wf
  obtain ⟨h1, hiss, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, b21, hus, houtS, hlastH, hchk, hcw, hfin, hrecvR, hps, inc0, hlast0, hm0, hgen⟩ :=
    hF hft
  rw [hlast] at hlast0; obtain rfl := Option.some.inj hlast0
  have hmssR : ready.congestion.mss.val ≤ 65535 := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact hcw.1; exact hcw.1
  have hcfgR : ready.rtt_config = row.rtt_config := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
  have hvalR : (RttProofs.config ready.rtt_config).Valid := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact h17; exact h17
  have hbndR : (RttProofs.tcp ready.rtt).Bounded := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact h18; exact h18
  have hloR : 1000 ≤ ready.rtt.rto.val := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact h19; exact h19
  have hhiR : ready.rtt.rto.val ≤ 60000 := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact h20; exact h20
  have hmax_eq : ready.send.max = ready.send.una := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact huna.symm; exact huna.symm
  have hest_rto : (RttProofs.tcp rowRto.rtt).estimate = (RttProofs.tcp ready.rtt).estimate :=
    TcpLayerTopTimersTickRto.retransmit_timeout_backoff_estimate
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      ready rowRto clk (by rw [hmax_eq]) (by rw [hmax_eq, Nat.sub_self]; decide)
      hmssR (hcfgR.trans hS.rtt_min_floor.2) hvalR hbndR hloR hhiR hnoR2R hrtoRun
  obtain ⟨rtoOut, hrunOut, _, hspecOut⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready clk (by rw [hmax_eq]) (by rw [hmax_eq, Nat.sub_self]; decide)
    hmssR (hcfgR.trans hS.rtt_min_floor.2) hvalR hbndR hloR hhiR
  have hrto_eq : rowRto = rtoOut := ok_inj (hrtoRun.symm.trans hrunOut)
  have hwait := ((hspecOut hnoR2R).resolve_right (fun wire => wire.1 hmax_eq)).2
  dsimp only at hwait
  let marked : conn.Conn Bf Rn :=
    @ite _ (TcpLayerTopTimersTickReturnRun.R1Hit ready clk) (Classical.propDecidable _)
      { TcpLayerTopTimersTickRto.clearLimitedTransmit ready with
        reports := match ready.retrans.r1_advised, ready.settings.reports with
          | false, conn.ReportSwitch.On => { ready.reports with r1 := true, pending := true }
          | _, _ => ready.reports
        incarnation := { (TcpLayerTopTimersTickRto.clearLimitedTransmit ready).incarnation with
          retrans := { ready.retrans with
            r1_advised := true
            negative_advice_owed := true
            retransmissions := rtoExpiryCount ready }
          cold_mask := if ready.retrans.r1_advised = true then
            (TcpLayerTopTimersTickRto.clearLimitedTransmit ready).cold_mask else
            (TcpLayerTopTimersTickRto.clearLimitedTransmit ready).cold_mask ||| conn.COLD_RX } }
      { TcpLayerTopTimersTickRto.clearLimitedTransmit ready with
        incarnation := { (TcpLayerTopTimersTickRto.clearLimitedTransmit ready).incarnation with
          retrans := { ready.retrans with
            retransmissions := rtoExpiryCount ready } } }
  have hwaitM : TcpLayerTopTimersTickRto.WaitingBackoff
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      marked rowRto clk := by
    have ite_conn_left_any : ∀ {P : Prop} (inst : Decidable P) (a b : conn.Conn Bf Rn),
        P → @ite _ P inst a b = a := fun _ _ _ h => ite_eq_left h
    have ite_conn_right_any : ∀ {P : Prop} (inst : Decidable P) (a b : conn.Conn Bf Rn),
        ¬ P → @ite _ P inst a b = b := fun _ _ _ h => ite_eq_right h
    rw [hrto_eq]
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · have h1u : _ := h1
      unfold TcpLayerTopTimersTickReturnRun.R1Hit at h1u
      simp only [marked, ite_conn_left_any _ _ _ h1]
      rw [ite_conn_left_any _ _ _ h1u] at hwait
      exact hwait
    · have h1u : _ := h1
      unfold TcpLayerTopTimersTickReturnRun.R1Hit at h1u
      simp only [marked, ite_conn_right_any _ _ _ h1]
      rw [ite_conn_right_any _ _ _ h1u] at hwait
      exact hwait
  clear hwait
  obtain ⟨rtt', deadline, hrttBnd, hrtoVal, hrtoLo, hrtoHi, hssVal, hdeadVal, hidleCases⟩ := hwaitM
  have hr1Iff : TcpLayerTopTimersTickReturnRun.R1Hit ready clk ↔ RtoR1Due row clk := by
    unfold TcpLayerTopTimersTickReturnRun.R1Hit RtoR1Due
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact Iff.rfl
  have hcmMarked : ColdMaskSound marked ∧
      (marked.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    have hdefReady : (ready.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, hbit, _⟩
      · rw [hrI]
      · exact hbit.trans (by rw [hrI])
    have hcmReady : ColdMaskSound ready := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _, hs, _⟩
      · refine ⟨fun ht => ?_, fun hr => ?_⟩
        · rw [hrI]
          exact hS.cold_mask_sound.1 (by unfold coldTx at ht ⊢; rw [hrI] at ht; exact ht)
        · rw [hrI]
          exact hS.cold_mask_sound.2 (by unfold coldRx at hr ⊢; rw [hrI] at hr; exact hr)
      · exact hs
    have hcmCleared := TcpLayerTopTimersTickCloseR2Row.coldMaskSound_clearLimitedTransmit ready hcmReady
    have hdefCleared : ((TcpLayerTopTimersTickRto.clearLimitedTransmit ready).cold_mask.val &&&
        conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) :=
      (TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred ready).trans hdefReady
    by_cases hr1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · simp only [marked, hr1, ↓reduceIte]
      refine ⟨⟨fun ht => ?_, fun hr => ?_⟩,
        (TcpLayerTopTimersTickRto.r1_cold_mask_deferred ready.retrans.r1_advised
          (TcpLayerTopTimersTickRto.clearLimitedTransmit ready).cold_mask).trans hdefCleared⟩
      · have htx0 : ((TcpLayerTopTimersTickRto.clearLimitedTransmit ready).cold_mask.val &&&
            conn.COLD_TX.val) ≠ 0 := hcmCleared.1 (by simpa [coldTx] using ht)
        cases hra : ready.retrans.r1_advised
        · have htx_disj : (conn.COLD_RX.val &&& conn.COLD_TX.val) = 0 := by
            unfold conn.COLD_RX conn.COLD_TX; decide
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [UScalar.val_or, Nat.and_or_distrib_right, htx_disj, Nat.or_zero]
          exact htx0
        · simpa [hra] using htx0
      · cases hra : ready.retrans.r1_advised
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [UScalar.val_or, Nat.and_or_distrib_right]
          have hrx_self : (conn.COLD_RX.val &&& conn.COLD_RX.val) ≠ 0 := by
            unfold conn.COLD_RX; decide
          intro hzero
          exact hrx_self (Nat.or_eq_zero_iff.1 hzero).2
        · simp only [↓reduceIte]
          have hr0 : coldRx (TcpLayerTopTimersTickRto.clearLimitedTransmit ready) = true := by
            unfold coldRx; rw [hra]; simp [TcpLayerTopTimersTickRto.clearLimitedTransmit]
          exact hcmCleared.2 hr0
    · simp only [marked, hr1, ↓reduceIte]
      exact ⟨⟨fun ht => hcmCleared.1 (by simpa [coldTx] using ht),
              fun hr => hcmCleared.2 (by simpa [coldRx] using hr)⟩, hdefCleared⟩
  have hwf : WaitingRowFields row rowI row1 marked rtt' deadline clk := by
    have hreadyKa : ready.keep_alive_from = rowI.keep_alive_from ∧
        ready.keep_alive_owed = rowI.keep_alive_owed := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> exact ⟨rfl, rfl⟩
    have hreadyBase :
        ready.state = row.state ∧ ready.send = row.send ∧ ready.rtt_config = row.rtt_config ∧
        ready.settings = row.settings ∧ ready.reopen = row.reopen ∧ ready.opened = row.opened ∧
        ready.probe_answered = row.probe_answered ∧ ready.idle = row.idle ∧
        ready.keep_alive_ms = row.keep_alive_ms ∧ ready.user_timeout_ms = row.user_timeout_ms ∧
        ready.now = clk ∧ ready.generation = row.generation ∧ ready.ends = row.ends ∧
        ready.bound = row.bound ∧ ready.reset = row.reset ∧ ready.congestion = row.congestion ∧
        ready.cc = row.cc ∧ ready.agreed = row.agreed ∧ ready.recv = row.recv ∧
        ready.recv_cold = row.recv_cold ∧ ready.send_buffer = row.send_buffer ∧
        ready.recv_buffer = row.recv_buffer ∧ ready.early = row.early ∧ ready.sacked = row.sacked ∧
        ready.karn = row.karn ∧ ready.resend = row.resend ∧
        ready.probes_unanswered = row.probes_unanswered ∧ ready.last_heard = row.last_heard ∧
        ready.outstanding_since = row.outstanding_since ∧ ready.tw_at_far = row.tw_at_far ∧
        ready.ack_delay_ms = row.ack_delay_ms ∧ ready.challenge = row.challenge ∧
        ready.tx_base_sum = row.tx_base_sum ∧ ready.tx_max_len = row.tx_max_len ∧
        ready.tos = row.tos ∧ ready.hop_limit = row.hop_limit ∧ ready.nagle = row.nagle ∧
        ready.has_rx_ack_window = row.has_rx_ack_window ∧
        ready.last_rx_ack_window = row.last_rx_ack_window ∧ ready.ts_recent = row.ts_recent ∧
        ready.last_ack_sent = row.last_ack_sent ∧ ready.timers.ack = row.timers.ack ∧
        ready.timers.time_wait = row.timers.time_wait ∧
        ready.timers.persist = row.timers.persist ∧ ready.ack_owed = row.ack_owed ∧
        ready.owes = true ∧ ready.send_cold = row.send_cold := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨rb1, rb2, rb3, rb4, rb5, rb6, rb7, rb8, rb9, rb10, rb11, rb12, rb13, rb14, rb15, rb16,
      rb17, rb18, rb19, rb20, rb21, rb22, rb23, rb24, rb25, rb26, rb27, rb28, rb29, rb30, rb31, rb32,
      rb33, rb34, rb35, rb36, rb37, rb38, rb39, rb40, rb41, rb42, rb43, rb44, rb45, rb46, rb47⟩ :=
      hreadyBase
    have hmarkedSc : marked.send_cold = { row.send_cold with
        limited_sent := marked.send_cold.limited_sent,
        limited_credit := marked.send_cold.limited_credit } := by
      dsimp only [marked, TcpLayerTopTimersTickRto.clearLimitedTransmit]
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [h1, ↓reduceIte] <;> rw [rb47]
    have hmarkedEq :
        marked.state = row.state ∧ marked.send = row.send ∧ marked.rtt_config = row.rtt_config ∧
        marked.settings = row.settings ∧ marked.reopen = row.reopen ∧ marked.opened = row.opened ∧
        marked.probe_answered = row.probe_answered ∧ marked.idle = row.idle ∧
        marked.keep_alive_ms = row.keep_alive_ms ∧ marked.user_timeout_ms = row.user_timeout_ms ∧
        marked.now = clk ∧ marked.generation = row.generation ∧ marked.ends = row.ends ∧
        marked.bound = row.bound ∧ marked.reset = row.reset ∧ marked.congestion = row.congestion ∧
        marked.cc = row.cc ∧ marked.agreed = row.agreed ∧ marked.recv = row.recv ∧
        marked.recv_cold = row.recv_cold ∧ marked.send_buffer = row.send_buffer ∧
        marked.recv_buffer = row.recv_buffer ∧ marked.early = row.early ∧ marked.sacked = row.sacked ∧
        marked.karn = row.karn ∧ marked.resend = row.resend ∧
        (∀ reduced : U64, { marked.ecn with reduced_until := reduced } =
          { row.ecn with timer_hold := false, reduced_until := reduced }) ∧
        marked.probes_unanswered = row.probes_unanswered ∧ marked.last_heard = row.last_heard ∧
        marked.outstanding_since = row.outstanding_since ∧ marked.tw_at_far = row.tw_at_far ∧
        marked.ack_delay_ms = row.ack_delay_ms ∧ marked.challenge = row.challenge ∧
        marked.tx_base_sum = row.tx_base_sum ∧ marked.tx_max_len = row.tx_max_len ∧
        marked.tos = row.tos ∧ marked.hop_limit = row.hop_limit ∧ marked.nagle = row.nagle ∧
        marked.has_rx_ack_window = row.has_rx_ack_window ∧
        marked.last_rx_ack_window = row.last_rx_ack_window ∧
        marked.ts_recent = row.ts_recent ∧ marked.last_ack_sent = row.last_ack_sent ∧
        marked.timers.ack = row.timers.ack ∧ marked.timers.time_wait = row.timers.time_wait ∧
        marked.timers.persist = row.timers.persist ∧ marked.ack_owed = row.ack_owed ∧
        marked.owes = true ∧ marked.keep_alive_from = rowI.keep_alive_from ∧
        marked.keep_alive_owed = rowI.keep_alive_owed := by
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;>
        exact ⟨rb1, rb2, rb3, rb4, rb5, rb6, rb7, rb8, rb9, rb10, rb11, rb12, rb13, rb14, rb15, rb16,
          rb17, rb18, rb19, rb20, rb21, rb22, rb23, rb24, rb25, rb26, hecnReady, rb27, rb28, rb29,
          rb30, rb31, rb32, rb33, rb34, rb35, rb36, rb37, rb38, rb39, rb40, rb41, rb42, rb43, rb44,
          rb45, rb46, hreadyKa.1, hreadyKa.2⟩
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18,
      m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32, m33, m34, m35, m36,
      m37, m38, m39, m40, m41, m42, m43, m44, m45, m46, m47, m48, _⟩ := hmarkedEq
    have mIsn : marked.isn = row.isn := by
      have hri := TcpLayerTopTimersTickDeferredReceipt.ready_isn hready
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;> exact hri
    have mChosen : marked.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by
      have hrc := TcpLayerTopTimersTickDeferredReceipt.ready_isn_chosen_at hready
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;> exact hrc
    have hackRowRto : rowRto.timers.ack = row.timers.ack ∧ rowRto.ack_owed = row.ack_owed ∧
        rowRto.timers.persist = row.timers.persist := by
      rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> exact ⟨m43, m46, m45⟩
    have hack_cases : (ackAt = seq.FAR ∨ ackAt = row.timers.ack) ∧
        (ack = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR) ∧
        (row.ack_owed = true → ack = true) := by
      split at hack
      · rename_i hdueAck
        obtain ⟨rfl, rfl⟩ := hack
        refine ⟨Or.inl rfl, fun _ => Or.inr (fun hf => by
          rw [hackRowRto.1] at hdueAck; rw [hf] at hdueAck; exact Nat.lt_irrefl _ hdueAck.2),
          fun _ => rfl⟩
      · obtain ⟨rfl, rfl⟩ := hack
        exact ⟨Or.inr hackRowRto.1, fun h0 => Or.inl (hackRowRto.2.1 ▸ h0),
          fun h0 => hackRowRto.2.1.trans h0⟩
    have hlkaM : marked.last_keep_alive = row.last_keep_alive := by
      have hm : marked.last_keep_alive = ready.last_keep_alive := by
        by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
          simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit]
      have hr : ready.last_keep_alive = rowI.last_keep_alive := by
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rfl
      rw [hm, hr]
      have hk := TcpLayerTopTimersTickCalmIdle.idleKept_last_keep_alive hready.idle
      exact hk
    have hmz : (row.send_cold.limited_credit ≠ 0#u8 →
        (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0) →
        marked.send_cold.limited_credit = 0#u8 := by
      intro hl
      have hz := TcpLayerTopTimersTickRto.clearLimitedTransmit_credit_zero ready (fun c => by
        rw [hready.limited_bit, hrI]
        exact hl (by rw [rb47] at c; exact c))
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [marked, h1, ↓reduceIte] <;> exact hz
    have hmiw : (marked.cold_mask.val &&& conn.COLD_IW.val) =
        (row.cold_mask.val &&& conn.COLD_IW.val) := by
      have hz := TcpLayerTopTimersTickRto.clearLimitedTransmit_iw ready
      have hr : (ready.cold_mask.val &&& conn.COLD_IW.val) =
          (row.cold_mask.val &&& conn.COLD_IW.val) := by rw [hready.iw_bit, hrI]
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · simp only [marked, h1, ↓reduceIte]
        split
        · exact hz.trans hr
        · have separate : conn.COLD_RX.val &&& conn.COLD_IW.val = 0 := by
            unfold conn.COLD_RX conn.COLD_IW
            decide
          rw [UScalar.val_or, Nat.and_or_distrib_right, separate, Nat.or_zero]
          exact hz.trans hr
      · simp only [marked, h1, ↓reduceIte]
        exact hz.trans hr
    rcases hidleCases with ⟨_, rfl⟩ | ⟨hon, ko, _, _, _, _, hko, _, rfl⟩ <;> rw [hrow1Eq] <;>
      exact {
        marked_credit_zero := hmz,
        cold_iw := hmiw,
        state := m1, send := m2, rtt := rfl, rtt_config := m3, settings := m4, reopen := m5,
        opened := m6, probe_answered := m7, idle := m8, keep_alive_ms := m9,
        user_timeout_ms := m10, now := m11, generation := m12, ends := m13, bound := m14,
        reset := m15, congestion := by rw [← m16, ← m2], cc := m17, agreed := m18, send_cold := hmarkedSc,
        recv := m19, recv_cold := m20, send_buffer := m21, recv_buffer := m22, early := m23,
        sacked := m24, karn := m25, resend := m26, ecn := by simp only [m27, m2], probes_unanswered := m28,
        last_heard := m29, outstanding_since := m30, tw_at_far := m31, ack_delay_ms := m32,
        challenge := m33, tx_base_sum := m34, tx_max_len := m35, tos := m36, hop_limit := m37,
        nagle := m38, has_rx_ack_window := m39, last_rx_ack_window := m40, ts_recent := m41,
        last_ack_sent := m42, timers_retransmit := rfl, timers_time_wait := m44, owes := m47,
        reports := rfl, retrans := rfl,
        probe_at := (by
          show marked.retrans.probe_at = row.retrans.probe_at
          rw [← (show ready.retrans = row.retrans by
            rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI])]
          dsimp only [marked]; split <;> rfl),
        cold_mask := rfl, keep_alive_from := m48,
        last_keep_alive := hlkaM, keep_alive_owed := by first | exact Or.inl rfl | (cases ko <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl, hon, hko.mp rfl⟩), timers_ack_cases := hack_cases.1, ack_owed_imp := hack_cases.2.1,
        ack_owed_mono := hack_cases.2.2,
        timers_persist_cases := hpers.imp id (fun h0 => h0.trans hackRowRto.2.2),
        timers_wake_eq := hwake, isn := mIsn, isn_chosen_at := mChosen }
  have hcold1 : ColdMaskSound row1 := by
    refine ⟨fun ht => ?_, fun hr => ?_⟩
    · rw [hwf.cold_mask]
      exact hcmMarked.1.1 (by
        unfold coldTx at ht ⊢
        rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> rw [hrow1Eq] at ht <;> exact ht)
    · rw [hwf.cold_mask]
      exact hcmMarked.1.2 (by
        unfold coldRx at hr ⊢
        rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> rw [hrow1Eq] at hr <;> exact hr)
  set nm := slotRecordId at_ row
  obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.1 hlast
  have hnm : nm ∈ names (toHostLog l) := hm0.in_names
  have hpair : endsToPair row.ends = inc.pair := hm0.pair_eq hft
  set p := endsToPair row.ends
  let na : Bool := @decide (RtoR1Due row clk) (Classical.propDecidable _)
  let rep : Bool := na && !row.retrans.r1_advised &&
    (match row.settings.reports with | .On => true | .Off => false)
  let entriesB : List (Entry Msg) := waitingBackoffEntries row clk
  have hentriesB : entriesB = rtoBackoffEntries clk.val none false na rep := rfl
  let es : List (CallsEv Msg) := entriesB.map (closeEv nm p)
  have hci := hRel.clock_inv
  have hle : row.now.val ≤ clk.val := hci.row_now_le at_ row hslot
  have hmem : inc ∈ cs nm := by rw [hcs]; simp
  have hok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
  have ⟨_, _, _, htr0⟩ := hok
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ clk.val := hci.host_time_le
  have htimes : ∀ ev ∈ inc.log, ∀ ta, ev.time = some ta → ta ≤ clk.val :=
    TcpLayerTopTimersTickShared.ev_time_le_of_recReads (hR.1 nm hnm)
      (fun x hx ta hta => hhost_t _ (TcpLayerTopRecoverable.mem_subLog hx) ta hta) inc hmem
  have retryClock := (hrec.retryDeferred hft huna hdef).2.1
  have traceTimes := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm inc hmem
  have retryLe := TcpLayerTopTimersRtoRfc.ordinary_rto_time_le traceTimes retryClock
  obtain ⟨hok', hno', hproto'⟩ := deferred_backoff_ok hm0 hft hntw hiss huna hdef
    hS.retrans_limits_wf hrec horig retryLe (hps.imp id (fun h0 => h0.trans hle))
    hret hnoR2 hok htimes armed
  let inc' : Inc Msg := Inc.appendOwn inc (entriesB.map Ev.entry)
  let cs' : Nat → List (Inc Msg) := TcpLayerTopTimersTickReads.csAppend cs nm pre inc (entriesB.map Ev.entry)
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' := by
    rw [toHostLog_append, toHostLog_closeEvs]
    refine TcpLayerTopTimersTickReads.hostReads_append_tick_reopens hR hnm hcs hpair entriesB
      hhost_t ?_ ?_ ?_ ?_ hok'
    · intro e he; rw [hentriesB] at he
      rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
    · intro e he; rw [hentriesB] at he
      rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> trivial
    · intro t0 ht0; rw [hentriesB] at ht0
      rcases mem_backoff ht0 with h0 | ⟨_, h0⟩ | h0 | h0 | h0 <;> cases h0
    · intro hend; change ended inc'.proto = true at hend
      rw [hproto', hm0.not_ended] at hend; cases hend
  have hcongClean := cong_clean_of_row hm0 hiss huna h8 htr0
  have hkeepFromLe : row.keep_alive_from.val ≤ row1.keep_alive_from.val := by
    rw [hwf.keep_alive_from]
    rcases hready.idle with rfl | ⟨_, _, _, _, _, _, hr1, rfl, _⟩
    · exact le_refl _
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> [exact le_refl _; exact le_refl _; exact b21.trans hle]
  have hkeepFromNow : row1.keep_alive_from.val ≤ clk.val := by
    rw [hwf.keep_alive_from]
    rcases hready.idle with rfl | ⟨_, _, _, _, _, _, hr1, rfl, _⟩
    · exact b21.trans hle
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> [exact b21.trans hle; exact b21.trans hle; exact le_refl _]
  have hbounds : HasFourTuple row.state → RowBounds row := fun _ => ⟨hiss, h3.trans h4, (span_of_room h6)⟩
  have hrttMark : marked.rtt = row.rtt := by
    have hreadyRtt : ready.rtt = row.rtt := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
      simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;>
      exact hreadyRtt
  have hsendMark : marked.send = row.send := by
    have hreadySend : ready.send = row.send := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
      simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;>
      exact hreadySend
  have hrm1 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm row1 inc' :=
    waiting_rowMatchesInc hm0 hbounds hcongClean hft hopen hiss huna h5 hdef hle hpair
      hrec horig htr0 hno' hproto' hwf (hrtoVal.trans (by rw [hrttMark]))
      (hssVal.trans (by rw [hrttMark, hsendMark])) hkeepFromLe
  have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hE : ∀ e ∈ entriesB, CloseEntry clk.val e := by
    intro e he
    rw [hentriesB, rtoBackoffEntries_eq] at he
    rcases Bool.dichotomy na with hna | hna <;> rcases Bool.dichotomy rep with hrep | hrep <;>
      rw [hna, hrep] at he <;>
      simp only [backoffRest, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    · rw [he]; simp [CloseEntry]
    · rcases he with rfl | rfl <;> simp [CloseEntry]
    · rcases he with rfl | rfl <;> simp [CloseEntry]
    · rcases he with rfl | rfl | rfl <;> simp [CloseEntry]
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ := closeEvs_frame (nm := nm) (p := p) hE
  have hiteL : ∀ {Q : Prop} (inst : Decidable Q) {α : Type} (a b : α), Q → @ite α Q inst a b = a := by
    intro Q inst α a b h; exact ite_eq_left h
  have hiteR : ∀ {Q : Prop} (inst : Decidable Q) {α : Type} (a b : α), ¬ Q → @ite α Q inst a b = b := by
    intro Q inst α a b h; exact ite_eq_right h
  have hreadyRet : ready.retrans = row.retrans := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
  have hreadySet : ready.settings = row.settings := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
  have hreadyRep : ready.reports = row.reports := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
  have hpendReports : ∀ r0, r0 ∈ rowPendingReports row1 ↔
      r0 ∈ rowPendingReports row ∨
        (rep = true ∧ r0 = .excessiveRetransmission) := by
    have hrepEq : rep = (@ite _ (TcpLayerTopTimersTickReturnRun.R1Hit ready clk) (Classical.propDecidable _)
        (!row.retrans.r1_advised && (match row.settings.reports with | .On => true | .Off => false)) false) := by
      classical
      dsimp only [rep, na]
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · rw [decide_eq_true (hr1Iff.mp h1), ite_eq_left h1]; rfl
      · rw [decide_eq_false (fun h => h1 (hr1Iff.mpr h)), ite_eq_right h1]; rfl
    intro r0
    rw [hrepEq]
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · have hB : row1.reports = TcpLayerTopTimersTickReturnRows.r1Reports row := by
        rw [hwf.reports]
        dsimp only [marked]
        rw [hiteL _ _ _ h1]
        unfold TcpLayerTopTimersTickReturnRows.r1Reports
        dsimp only
        rw [hreadyRet, hreadySet, hreadyRep]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl
      rw [hiteL _ _ _ h1]
      have hEq : rowPendingReports row1 =
          rowPendingReports
            { row with reports := TcpLayerTopTimersTickReturnRows.r1Reports row } := by
        unfold rowPendingReports; rw [hB]
      rw [hEq]; exact rowPendingReports_r1_mem row r0
    · have hB : row1.reports = row.reports := by
        rw [hwf.reports]
        dsimp only [marked]
        rw [hiteR _ _ _ h1]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      rw [hiteR _ _ _ h1]
      simp only [Bool.false_eq_true, false_and, or_false]
      unfold rowPendingReports; rw [hB]
  have hprs : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔ ((n, r) ∈ prs ∧ n ≠ nm) ∨
          (n = nm ∧ r ∈ rowPendingReports row1) := by
    have foldReports (na0 rep0 : Bool) (prs : List (Nat × Report)) :
        pendingReportsFrom prs
          ((rtoBackoffEntries clk.val none false na0 rep0 : List (Entry Msg)).map (closeEv nm p)) =
        some (if rep0 then upsertReport prs nm .excessiveRetransmission else prs) := by
      cases na0 <;> cases rep0 <;> rfl
    have hpf : ∀ prs, pendingReportsFrom prs es =
        some (if rep then upsertReport prs nm .excessiveRetransmission else prs) := by
      intro prs; dsimp only [es]; rw [hentriesB]; exact foldReports na rep prs
    intro prs hprs0 hnd hmem0
    refine ⟨if rep then upsertReport prs nm .excessiveRetransmission else prs, ?_, ?_, ?_⟩
    · unfold pendingReports at hprs0 ⊢
      rw [pendingReportsFrom_append, hprs0, Option.bind_some, hpf]
    · cases hrep : rep
      · exact hnd
      · exact (TcpLayerTopTimersTickShared.upsertReport_r1_spec nm prs hnd).1
    · intro n r
      cases hrep : rep with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hn : n = nm
        · subst n
          simp only [hmem0, hpendReports, hrep, Bool.false_eq_true, false_and, or_false,
            ne_eq, not_true_eq_false, and_false, false_or, true_and]
        · simp only [hn, ne_eq, not_false_eq_true, and_true, false_and, or_false]
      | true =>
        simp only [↓reduceIte]
        rw [(TcpLayerTopTimersTickShared.upsertReport_r1_spec nm prs hnd).2]
        by_cases hn : n = nm
        · subst n
          constructor
          · rintro (heq | hmem')
            · obtain ⟨_, rfl⟩ := Prod.mk.inj heq
              exact Or.inr ⟨rfl, (hpendReports _).2 (Or.inr ⟨hrep, rfl⟩)⟩
            · exact Or.inr ⟨rfl, (hpendReports _).2 (Or.inl ((hmem0 r).1 hmem'))⟩
          · rintro (⟨_, hne⟩ | ⟨_, hr1⟩)
            · exact (hne rfl).elim
            · rcases (hpendReports _).1 hr1 with hr0 | ⟨_, rfl⟩
              · exact Or.inr ((hmem0 r).2 hr0)
              · exact Or.inl rfl
        · constructor
          · rintro (heq | hmem')
            · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; exact (hn rfl).elim
            · exact Or.inl ⟨hmem', hn⟩
          · rintro (⟨hmem', _⟩ | ⟨heq, _⟩)
            · exact Or.inr hmem'
            · exact (hn heq).elim
  have hpend' : row1.reports.pending = true ↔ rowPendingReports row1 ≠ [] := by
    obtain ⟨_, _, _, hpm, _⟩ := hRel.host_queue.pending_reports_match
    have hrowEq := hpm at_ row hslot
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · have hB : row1.reports = TcpLayerTopTimersTickReturnRows.r1Reports row := by
        rw [hwf.reports]
        dsimp only [marked]
        rw [hiteL _ _ _ h1]
        unfold TcpLayerTopTimersTickReturnRows.r1Reports
        dsimp only
        rw [hreadyRet, hreadySet, hreadyRep]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl
      have hmemR1 : ∀ r0, r0 ∈ rowPendingReports row1 ↔
          r0 ∈ rowPendingReports row ∨
            ((!row.retrans.r1_advised &&
              (match row.settings.reports with | .On => true | .Off => false)) = true ∧
              r0 = .excessiveRetransmission) := by
        intro r0
        have hEq : rowPendingReports row1 =
            rowPendingReports { row with reports := TcpLayerTopTimersTickReturnRows.r1Reports row } := by
          unfold rowPendingReports; rw [hB]
        rw [hEq]; exact rowPendingReports_r1_mem row r0
      constructor
      · intro hp1
        rw [hB, TcpLayerTopTimersTickReturnRows.r1Reports_pending] at hp1
        rw [Bool.or_eq_true] at hp1
        rcases hp1 with hp0 | hfresh
        · obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ (hrowEq.1 hp0)
          exact List.ne_nil_of_mem ((hmemR1 r0).2 (Or.inl hr0))
        · unfold TcpLayerTopTimersTickReturnRows.r1Fresh at hfresh
          have hmem : (!row.retrans.r1_advised &&
              (match row.settings.reports with | .On => true | .Off => false)) = true := by
            cases hrad : row.retrans.r1_advised with
            | true => rw [hrad] at hfresh; simp at hfresh
            | false =>
              cases hrepS : row.settings.reports with
              | Off => rw [hrad, hrepS] at hfresh; simp at hfresh
              | On => exact rfl
          exact List.ne_nil_of_mem ((hmemR1 .excessiveRetransmission).2 (Or.inr ⟨hmem, rfl⟩))
      · intro hne
        obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ hne
        rcases (hmemR1 r0).1 hr0 with hr0' | ⟨hfresh, _⟩
        · rw [hB, TcpLayerTopTimersTickReturnRows.r1Reports_pending,
            hrowEq.2 (List.ne_nil_of_mem hr0'), Bool.true_or]
        · rw [hB, TcpLayerTopTimersTickReturnRows.r1Reports_pending]
          have hf : TcpLayerTopTimersTickReturnRows.r1Fresh row = true := by
            unfold TcpLayerTopTimersTickReturnRows.r1Fresh
            cases hrad : row.retrans.r1_advised with
            | true => rw [hrad] at hfresh; simp at hfresh
            | false =>
              cases hrepS : row.settings.reports with
              | Off => rw [hrad, hrepS] at hfresh; simp at hfresh
              | On => exact rfl
          rw [hf, Bool.or_true]
    · have hB : row1.reports = row.reports := by
        rw [hwf.reports]
        dsimp only [marked]
        rw [hiteR _ _ _ h1]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      have hEq : rowPendingReports row1 = rowPendingReports row := by
        unfold rowPendingReports; rw [hB]
      rw [hB, hEq]; exact hrowEq
  have hmarkedIdle : marked.idle = row.idle := by
    have h1 : ready.idle = row.idle := by rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact h1
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact h1
  have hidleBounds :
      (row1.user_timeout_at ≠ seq.FAR → row1.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple row1.state ∧
        (row1.send.una.val < row1.send.max.val ∨
          (row1.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row1.probes_unanswered.val))) ∧
      (row1.timers.idle ≠ seq.FAR → IdleEligibleOrUserTimeoutActive row1 ∧
        ∃ t_arm, t_arm ≤ row1.now.val ∧ t_arm < row1.timers.idle.val) ∧
      row1.timers.idle.val = min row1.keep_alive_at.val row1.user_timeout_at.val ∧
      (row1.keep_alive_ms = seq.FAR → row1.keep_alive_owed = .No) ∧
      (row1.idle = .Off → row1.keep_alive_at = seq.FAR ∧ row1.user_timeout_at = seq.FAR ∧
        row1.keep_alive_owed = .No) ∧
      (row1.idle = .On → row1.keep_alive_at.val = keepAliveDeadline row1 ∧
        row1.user_timeout_at.val = userTimeoutDeadline row1) := by
    have hkaOff1 : row1.keep_alive_ms = seq.FAR → row1.keep_alive_owed = .No :=
      TcpLayerTopTimersBackoffIdle.owed_due_keep_alive_on (t := clk.val)
        (hwf.keep_alive_owed.imp_right (fun h => ⟨h.1, h.2.2⟩))
    cases ho : row.idle
    · have hidleOffM : marked.idle = .Off := hmarkedIdle.trans ho
      rcases hready.idle with hId | ⟨hon, _⟩
      · rcases hidleCases with ⟨_, rfl⟩ | ⟨honM, _⟩
        · have h1 := hS.idle_deadlines_exact.2.2.1 ho
          have hreadyKaUt : ready.keep_alive_at = row.keep_alive_at ∧
              ready.user_timeout_at = row.user_timeout_at ∧ ready.timers.idle = row.timers.idle := by
            rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hId] <;> exact ⟨rfl, rfl, rfl⟩
          have hmarkedKaUt : marked.keep_alive_at = row.keep_alive_at ∧
              marked.user_timeout_at = row.user_timeout_at ∧ marked.timers.idle = row.timers.idle := by
            by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
            · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact hreadyKaUt
            · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact hreadyKaUt
          have hk1 : row1.keep_alive_at = seq.FAR ∧ row1.user_timeout_at = seq.FAR ∧
              row1.timers.idle = seq.FAR := by
            rw [hrow1Eq]
            refine ⟨hmarkedKaUt.1.trans h1.1, hmarkedKaUt.2.1.trans h1.2.1, ?_⟩
            rw [hmarkedKaUt.2.2]
            exact UScalar.eq_of_val_eq (by rw [hS.idle_deadlines_exact.1, h1.1, h1.2.1, Nat.min_self])
          refine ⟨fun hne => absurd hk1.2.1 hne, fun hne => absurd hk1.2.2 hne, ?_, hkaOff1,
            fun _ => ⟨hk1.1, hk1.2.1, hkaOff1 (hwf.keep_alive_ms.trans (hidleOff.1 ho).1)⟩,
            fun hon => absurd (hwf.idle.trans ho) (by rw [hon]; exact fun h => nomatch h)⟩
          rw [hk1.1, hk1.2.1, hk1.2.2, Nat.min_self]
        · rw [show marked.incarnation.idle = marked.idle from rfl, hidleOffM] at honM; cases honM
      · rw [ho] at hon; cases hon
    · have honM : marked.idle = .On := hmarkedIdle.trans ho
      rcases hidleCases with ⟨hoffM, _⟩ | ⟨_, ko, _, _, _, _, _, harm, _⟩
      · rw [show marked.incarnation.idle = marked.idle from rfl, honM] at hoffM; cases hoffM
      · have hissBacked : HasFourTuple marked.state → marked.send.iss.val ≤ marked.send.una.val := by
          intro _; rw [hsendMark]; exact hiss
        let backed : conn.Conn Bf Rn := { marked with
          incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss))
          incarnation.congestion.recover := marked.incarnation.send.una
          incarnation.timers.retransmit := deadline
          incarnation.rtt := rtt'
          incarnation.keep_alive_owed := ko }
        obtain ⟨ka', ut', idleT', wakeT', harm', hka', hut', hidle', _⟩ :=
          TcpLayerTopTimersTickRow.arm_idle_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            backed hissBacked
        have heq := ok_inj (harm.symm.trans harm')
        have hkaSame : keepAliveDeadline row1 = keepAliveDeadline backed := by
          rw [hrow1Eq, heq]; rfl
        have hutSame : userTimeoutDeadline row1 = userTimeoutDeadline backed := by
          rw [hrow1Eq, heq]; rfl
        exact waiting_idle_bounds hft huna hkaMs hutMs hkaOff1
          hwf.state hwf.send hwf.idle hwf.keep_alive_ms hwf.user_timeout_ms
          hwf.now hkeepFromNow ho
          (by rw [hkaSame, hrow1Eq, heq]; exact hka')
          (by rw [hutSame, hrow1Eq, heq]; exact hut')
          (by rw [hrow1Eq, heq]; exact hidle')
  have hisn1 : row1.isn = row.isn := by
    have hreadyIsn : ready.incarnation.isn = row.incarnation.isn := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hmarkedIsn : marked.incarnation.isn = row.incarnation.isn := by
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact hreadyIsn
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact hreadyIsn
    rcases hidleCases with ⟨_, hrtoB⟩ | ⟨_, _, _, _, _, _, _, _, hrtoB⟩ <;>
      rw [hrow1Eq, hrtoB] <;> exact hmarkedIsn
  have hslot1 : SlotInv laws config key cs' (l ++ es) clk
      (row1.reports.pending || s.reports_owed)
      (row1.retrans.negative_advice_owed || s.advice_owed) at_ row1 := by
    have hid : slotRecordId at_ row1 = nm := by
      dsimp only [nm]; unfold slotRecordId tcpNameId; rw [hwf.generation]
    have hlast' : (cs' (slotRecordId at_ row1)).getLast? = some inc' := by
      rw [hid]; simp [cs', TcpLayerTopTimersTickReads.csAppend,
        TcpLayerTopTimersTickReads.extendMany, inc', Inc.appendOwn]
    have hact0 : ActiveAt laws cs l at_ row inc := ⟨hlive, hlast, hm0⟩
    have hcur : ∀ c, ActiveAt laws cs' (l ++ es) at_ row1 c → c = inc' := fun c hc => by
      have := hc.2.1; rw [hlast'] at this; exact (Option.some.inj this).symm
    have hrm1' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row1) row1 inc' := by
      rw [hid]; exact hrm1
    have hrtoFloor : row1.timers.retransmit ≠ seq.FAR → ∃ t_arm, t_arm ≤ row1.now.val ∧
        min (t_arm + max 1000 row1.rtt.rto.val) seq.FAR.val ≤ row1.timers.retransmit.val := by
      intro _; refine ⟨clk.val, by rw [hwf.now], ?_⟩
      rw [hwf.rtt, Nat.max_eq_right hrtoLo, hwf.timers_retransmit, hdeadVal]
    have hpersFloor : row1.timers.persist ≠ seq.FAR → ∃ t_arm, t_arm ≤ row1.now.val ∧
        min (t_arm + 1) seq.FAR.val ≤ row1.timers.persist.val := by
      intro hne
      rcases hwf.timers_persist_cases with hfar | hsame
      · exact (hne hfar).elim
      · obtain ⟨t0, ht0, hb0⟩ := hS.persist_floor inc hact0 (fun h0 => hne (hsame.trans h0))
        exact ⟨t0, by rw [hwf.now]; exact ht0.trans hle, hsame ▸ hb0⟩
    have hpersAtUna : PersistWake clk row1 := by
      intro hne
      rcases hwf.timers_persist_cases with hfar | hsame
      · exact (hne hfar).elim
      · rcases hS.persist_at_una inc hact0 (fun h0 => hne (hsame.trans h0)) with hnu | ⟨hst, hbd⟩
        · exact Or.inl (by rw [hwf.send]; exact hnu)
        · exact Or.inr ⟨by rw [hwf.agreed]; exact hst, by rw [hsame]; exact hbd⟩
    have howed : RowReadyOrDeferred row1 := Or.inl hwf.owes
    have hr2SynEq : row1.retrans.r2_syn_ms = row.retrans.r2_syn_ms := by
      rw [hwf.retrans]
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hunaSinceEq : row1.retrans.una_since = row.retrans.una_since := by
      rw [hwf.retrans]
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hprobeSinceEq : row1.retrans.probe_since = row.retrans.probe_since := by
      rw [hwf.retrans]
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hcloseRepEq : row1.reports.close = row.reports.close := by
      rw [hwf.reports]
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]
        cases ready.retrans.r1_advised <;> cases ready.settings.reports <;> dsimp only <;>
          rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    refine {
      row_now_le := by rw [hwf.now]
      row_ecn_hold_clock := fun _ _ hh _ => by rw [hwf.ecn] at hh; cases hh
      row_fresh_isn := hS.row_fresh_isn.of_frame (fun f => by rw [← hwf.reopen]; exact f)
        hwf.isn hwf.state hwf.send hwf.ends hwf.isn_chosen_at (Nat.le_refl _)
      reports_owed_sound := fun h0 => (Bool.or_eq_false_iff.1 h0).1
      advice_owed_sound := fun h0 => (Bool.or_eq_false_iff.1 h0).1
      cold_mask_sound := hcold1
      live_no_reset := by simpa only [hwf.state, hwf.reset] using hS.live_no_reset
      live_no_close_report := by simpa only [hwf.state, hcloseRepEq] using hS.live_no_close_report
      est_fin_none := by simpa only [hwf.state, hwf.send] using hS.est_fin_none
      est_recv_fin := by simpa only [hwf.state, hwf.recv] using hS.est_recv_fin
      rx_shift_eq := by simpa only [hwf.recv_buffer] using hS.rx_shift_eq
      retrans_limits_wf := by simpa only [hr2SynEq] using hS.retrans_limits_wf
      syn_una_iss_sync := by simpa only [hwf.state, hwf.send] using hS.syn_una_iss_sync
      ts_offset_sync := by simpa only [hwf.state, hwf.ends, hwf.send_cold] using hS.ts_offset_sync
      receive_shift_sync := by simpa only [hwf.state, hwf.agreed] using hS.receive_shift_sync
      pre_sync_clean := by
        simpa only [hwf.state, hwf.send, hwf.recv, hwf.recv_buffer, hwf.send_buffer, hwf.early,
          hwf.agreed] using hS.pre_sync_clean
      send_max_le_buf := by
        simpa only [hwf.state, hwf.send, textStart, hwf.send_buffer] using hS.send_max_le_buf
      slot_wf := by
        have w := hS.slot_wf
        exact
          { recv_ring := by simpa only [hwf.recv_buffer] using w.recv_ring
            send_ring := by simpa only [hwf.send_buffer] using w.send_ring
            recv_storage := by simpa only [hwf.recv_buffer] using w.recv_storage
            send_storage := by simpa only [hwf.send_buffer] using w.send_storage
            early_rows := by simpa only [hwf.early] using w.early_rows
            sacked_rows := by simpa only [hwf.sacked] using w.sacked_rows
            sack_board := by simpa only [TcpLayerSackInv.SackBoardInv, hwf.send, hwf.sacked] using w.sack_board
            early_runs := by simpa only [hwf.recv, hwf.recv_buffer, hwf.early] using w.early_runs
            ack_delay_le := by simpa only [hwf.ack_delay_ms] using w.ack_delay_le
            challenge_le := by simpa only [hwf.settings, hwf.challenge] using w.challenge_le
            keep_alive_ms_ok := by simpa only [hwf.keep_alive_ms] using w.keep_alive_ms_ok
            user_timeout_ms_ok := by simpa only [hwf.user_timeout_ms] using w.user_timeout_ms_ok
            idle_off_iff := by simpa only [hwf.idle, hwf.keep_alive_ms, hwf.user_timeout_ms] using w.idle_off_iff
            closed := fun hc => absurd (hwf.state.symm.trans hc) hlive
            listener := fun hl => absurd (hwf.state.symm.trans hl) (ne_listen_of_ft hft)
            connected := fun _ => by
              refine
                { iss_min := ?_,
                  iss_le_una := ?_,
                  una_le_next := ?_,
                  next_le_max := ?_,
                  max_lt_limit := ?_,
                  send_room := ?_,
                  send_window_limit := ?_,
                  max_window_limit := ?_,
                  send_shift_le := ?_,
                  receive_shift_le := ?_,
                  irs_min := ?_,
                  irs_le_next := ?_,
                  next_le_edge := ?_,
                  window_limit := ?_,
                  window_fits_shift := ?_,
                  edge_lt_limit := ?_,
                  config_valid := ?_,
                  estimate_bounded := ?_,
                  rto_min := ?_,
                  rto_max := ?_,
                  keep_alive_from := ?_,
                  una_since := ?_,
                  outstanding_since := ?_,
                  last_heard := ?_,
                  tx_checksum_mtu := ?_,
                  congestion_wf := ?_,
                  fin_sent := ?_,
                  window_storage := ?_,
                  probe_since := ?_,
                  matched := ⟨inc', hlast', hrm1', by rw [hwf.generation]; exact hgen⟩ }
              all_goals try simp only [hwf.send, hwf.rtt, hwf.rtt_config, hwf.now, hwf.congestion, hwf.cc, hwf.agreed, hwf.recv, hwf.send_buffer, hwf.recv_buffer, hwf.last_heard, hwf.outstanding_since, hunaSinceEq, hprobeSinceEq]
              exacts [h1,
                hiss,
                h3,
                h4,
                h5,
                ⟨h6.1, (slotSpan_of_eqs h6 hwf.send (by rw [hwf.send_buffer]) hisn1).2⟩,
                h7,
                h8,
                h9,
                h10,
                h11,
                h12,
                h13,
                h14,
                h15,
                h16,
                h17,
                hrttBnd,
                hrtoLo,
                hrtoHi,
                hkeepFromNow,
                hus.trans hle,
                houtS.trans hle,
                hlastH.trans hle,
                (by simpa only [TxChecksumAndMtuOk, hwf.ends, hwf.tx_base_sum, hwf.tx_max_len] using hchk),
                (by unfold CongestionWf; exact ⟨hcw.1, h1.trans hiss, Nat.lt_of_le_of_lt (h3.trans h4) h5⟩),
                (by simpa only [textStart, hwf.send, hwf.send_buffer] using hfin),
                hrecvR,
                hps.imp id (fun h0 => h0.trans hle)] }
      reopen_saved_sync := fun inc1 ha htw' => by
        obtain rfl := hcur inc1 ha
        rw [hwf.reopen] at htw'
        obtain ⟨b1, b2, sv, pre0, prev, hs, hc, hb, hbSeat⟩ := hS.reopen_saved_sync inc hact0 htw'
        have hpre : pre = pre0 ++ [prev] := List.append_inj_left' (by rw [← hcs, hc]; simp) rfl
        refine ⟨hwf.state.trans b1, b2, sv, pre0, prev, by rw [hwf.reopen]; exact hs,
          by rw [hid]; simp [cs', TcpLayerTopTimersTickReads.csAppend,
            TcpLayerTopTimersTickReads.extendMany, inc', Inc.appendOwn, hpre], ?_, TcpLayerTopInv.ReopenSeatIss.of_eqs hbSeat hwf.send hwf.reopen hisn1⟩
        rw [hwf.settings, hwf.reopen, hwf.ends, hwf.recv_buffer, hwf.now]
        exact reopenBody_now_mono (reopenBody_backoff clk.val none false na rep hb) hle
      rto_floor := fun _ _ hne => hrtoFloor hne
      persist_floor := fun _ _ hne => hpersFloor hne
      persist_at_una := fun _ _ => hpersAtUna
      time_wait_exact := fun _ _ htw' => absurd (hwf.state.symm.trans htw') hntw
      time_wait_only := fun _ => by
        change row1.timers.time_wait = seq.FAR ∧ row1.tw_at_far = false
        rw [hwf.timers_time_wait, hwf.tw_at_far]; exact hS.time_wait_only hntw
      user_timeout_valid := hidleBounds.1
      idle_positive_and_eligible := hidleBounds.2.1
      idle_deadlines_exact := ⟨hidleBounds.2.2.1, hidleBounds.2.2.2.1, hidleBounds.2.2.2.2.1,
        hidleBounds.2.2.2.2.2,
        TcpLayerTopTimersBackoffIdle.kaOwedDue_of_owed_due (t := clk.val) (by rw [hwf.now])
          (hwf.keep_alive_owed.imp_right (fun h => ⟨h.1, h.2.2⟩))⟩
      rtt_min_floor := by simpa only [hwf.rtt_config] using hS.rtt_min_floor
      timers_wake_eq := hwf.timers_wake_eq
      owed_conn_replies := fun _ _ _ => howed
      active_open_syn_due := fun _ _ _ _ => Or.inl howed
      ack_deadline_armed := fun inc1 idx rx ha hrx hneed hnoAck => by
        obtain rfl := hcur inc1 ha
        rw [hproto'] at hrx hneed hnoAck
        obtain ⟨c1, c2, c3, hd⟩ := hS.ack_deadline_armed inc idx rx hact0 hrx hneed hnoAck
        refine ⟨by rw [hwf.state]; exact c1, by rw [hwf.state]; exact c2,
          by rw [hwf.state]; exact c3, ?_⟩
        rcases hd with ⟨ho, _⟩ | ⟨ho, _, _⟩ | ⟨hfinA, hdeadA⟩
        · exact Or.inl ⟨hwf.ack_owed_mono ho, hwf.owes⟩
        · exact Or.inl ⟨hwf.ack_owed_mono ho, hwf.owes⟩
        · rcases hwf.timers_ack_cases with hfar | hsame
          · have hackTrue : row1.ack_owed = true := by
              split at hack
              · rw [hrow1Eq]; exact hack.1
              · exfalso
                have h1 : row1.timers.ack = row.timers.ack := by
                  have hreadyAck : ready.timers.ack = row.timers.ack := by
                    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
                  have hmarkedAck : marked.timers.ack = row.timers.ack := by
                    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
                    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact hreadyAck
                    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact hreadyAck
                  rw [hrow1Eq]; refine hack.2.trans ?_
                  rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> exact hmarkedAck
                exact hfinA (h1.symm.trans hfar)
            exact Or.inl ⟨hackTrue, hwf.owes⟩
          · exact Or.inr (Or.inr ⟨hsame.symm ▸ hfinA, hsame.symm ▸ hdeadA⟩)
      unacked_rto_armed := fun inc1 t0 ha heo => by
        obtain rfl := hcur inc1 ha
        rw [hproto'] at heo
        change earliestOutstanding inc.agreed inc.proto = some t0 at heo
        have := TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm0 hft hiss huna
        rw [this] at heo; cases heo
      unacked_retransmit_armed := fun _ _ hlt => by
        rw [hwf.send, huna] at hlt
        exact (Nat.lt_irrefl _ hlt).elim
      zwp_armed := fun _ _ _ _ _ => ⟨fun _ => Or.inl howed, fun _ => Or.inl howed⟩
      fin_queued_progress := fun _ _ _ => Or.inl howed
      fin_queued_ready := fun _ _ _ _ _ _ => howed
      unsent_progress := fun _ _ _ _ _ _ => Or.inl howed
      pending_reset_tracked := fun _ => hwf.owes
      pending_report_pullable := fun inc1 ha hnot => by
        obtain rfl := hcur inc1 ha
        exact (hnot hno').elim }
  let installed : Tcp M Bf Rn Rw Ow := raiseFlags row1 { s with rows := back (some row1) }
  have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hatNow := TcpLayerTopTimersTickShared.at_of_time_list (tcpHostForm config.receive_bytes key) htime
  have hownEs : ∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e :=
    fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
  have framed := TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
    (recordsFit := fun records => records = cs')
    (hdtw := fun _ h _ _ => TcpLayerTopInv.DeferredTwLive.frame h hwf.state hwf.timers_time_wait
      hwf.tw_at_far)
    hRel hslot hup TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
    hwf.generation hwf.ends hwf.bound hwf.reset hlive (Or.inl hwf.state)
    (fun _ hb => ⟨hlive, by
      have hbit : (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
        rw [hwf.cold_mask]; exact hcmMarked.2
      rwa [← hbit]⟩)
    hhost (closeEvs_no_wire_close_of_close hE) (closeEvs_no_rtt_cleared_of_close hE) hxopen hxtime hsilent htime howed hprs hpend'
    hR hRows oldNotBefore oldDue (by
      intro _
      refine ⟨cs', inc', hR',
        (fun n hn => by simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn),
        (fun c hc => by
          simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm,
            TcpLayerTopTimersTickReads.extendMany] at hc
          rw [hcs, List.dropLast_concat]
          rcases List.mem_append.1 hc with hc | hc
          · exact Or.inl hc
          · exact Or.inr (List.mem_singleton.1 hc)),
        hRows.reopen_no_syn_data nm hnm inc hmem,
        (fun hli => by
          have hended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen inc'.toConn hli
          change TcpProtoSpec.ended inc'.proto = true at hended
          rw [hproto', hm0.not_ended] at hended; cases hended),
        (by rw [hproto']; exact hRows.all_syns_ws nm hnm inc hmem),
        hslot1,
        (fun hcl => absurd (hwf.state.symm.trans hcl) hlive),
        (fun _ => hrm1), rfl⟩)
  obtain ⟨keptRel, _, reads', rows', nb', due', off, rfl⟩ := framed
  have hstep : TcpLayerTopFrameHost.SlotStep mem laws s installed cs cs' l es clk.val
      at_ row row1 pre inc inc' :=
    { slot := hslot
      at_row := hup.at_row
      count := hup.count
      other := hup.other
      generation_eq := hwf.generation
      cs_nm := hcs
      cs'_nm := by
        simp [cs', TcpLayerTopTimersTickReads.csAppend, nm,
          TcpLayerTopTimersTickReads.extendMany, inc', Inc.appendOwn]
      cs'_other := fun n hn => by simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hm0
      quiet := fun h0 hh0 => by
        rw [hhost] at hh0
        obtain ⟨tg, htg, rfl⟩ := List.mem_map.1 hh0
        exact ⟨tg, rfl, hxopen tg htg, hxtime tg htg⟩
      clk_le := by rw [hup.clock]
      reports_owed := TcpLayerTopTimersTickHost.raiseFlags_ro }
  have onTime' : OnTime (tcpHostForm config.receive_bytes key) l es clk.val clk.val :=
    (onTime_backoff_of_step hRel hR hRows keptRel reads' rows' hstep hup.clock hlive hwf.state
      (reduced := false) (by simpa only [cwOpt, List.append_nil] using hproto') hatNow hownEs
      (fun _ found _ feedback same => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
        cases x <;> simp [closeEv] at same)).2.2
  have hnoLis : backToListen row.state row1.state = false := by
    rw [hwf.state]; rcases open_cases hopen with hs | hs | hs | hs <;> simp [backToListen, hs]
  have hclF_st : TcpLayerTopTimersTickTake.stateClosed row1.state = false := by
    rw [hwf.state]; rcases open_cases hopen with hs | hs | hs | hs <;>
      simp [TcpLayerTopTimersTickTake.stateClosed, hs]
  have selected := tick_row_for_take_spec mem s at_ clk row row1 back hmut hdispatch
  rw [hnoLis, hclF_st] at selected
  simp only [Bool.false_eq_true, ↓reduceIte] at selected
  have hpair_tick := ok_inj (htick.symm.trans selected)
  have hclF : closed = false := (Prod.mk.inj hpair_tick).1
  have hafterInst : after = installed := (Prod.mk.inj hpair_tick).2
  subst hclF hafterInst
  have hslot_after : SlotSome mem installed at_ row1 := by
    obtain ⟨n, hn, hlt, _⟩ := hslot
    obtain ⟨_, srd⟩ := laws.rows.2.1 s.rows at_ row back hmut row1
    exact ⟨n, hup.count.trans hn, hlt, by
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) at_ = ok (some row1)
      rw [srd]; simp⟩
  have hcntAfter0 : (rtoExpiryCount row).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
        (UInt32.ofNat row.send.una.val)) U8.max :=
    (deferred_rtoStallSince_and_count (now := clk) hm0 hft hntw hiss huna hdef hrec horig htr0
      armed).2.2.2.2
  have hcount1' : row1.retrans.retransmissions = rtoExpiryCount row := by
    have hrtoEqCnt : rtoExpiryCount ready = rtoExpiryCount row := by
      unfold rtoExpiryCount
      have hrs : ready.send = row.send := by
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      have hrp : ready.incarnation.probe_answered = row.incarnation.probe_answered := by
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      simp only [hrs, hreadyRet, hrp]
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact hrtoEqCnt
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact hrtoEqCnt
  have hadv1 : row1.retrans.r1_advised = true ↔ row.retrans.r1_advised = true ∨ RtoR1Due row clk := by
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]
      exact ⟨fun _ => Or.inr (hr1Iff.mp h1c), fun _ => rfl⟩
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]
      change ready.retrans.r1_advised = true ↔ _
      rw [hreadyRet]
      exact ⟨Or.inl, fun h => h.resolve_right (fun d => h1c (hr1Iff.mpr d))⟩
  have hrtoCountAfter : row1.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
        (UInt32.ofNat row.send.una.val)) U8.max := by
    obtain ⟨_, _, _, _, hcntAfter⟩ :=
      deferred_rtoStallSince_and_count (now := clk) hm0 hft hntw hiss huna hdef hrec horig htr0
        armed
    have hrtoEqCnt : rtoExpiryCount ready = rtoExpiryCount row := by
      unfold rtoExpiryCount
      have hrs : ready.send = row.send := by
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      have hrr : ready.retrans = row.retrans := hreadyRet
      have hrp : ready.incarnation.probe_answered = row.incarnation.probe_answered := by
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      simp only [hrs, hrr, hrp]
    rw [← hcntAfter, hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact congrArg UScalar.val hrtoEqCnt
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact congrArg UScalar.val hrtoEqCnt
  have hfh1 : row1.retrans.first_handoff = .Deferred := by
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; change ready.retrans.first_handoff = _; rw [hreadyRet]; exact hdef
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; change ready.retrans.first_handoff = _; rw [hreadyRet]; exact hdef
  have hus1 : row1.retrans.retry_since = row.retrans.retry_since := by
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; change ready.retrans.retry_since = _; rw [hreadyRet]
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; change ready.retrans.retry_since = _; rw [hreadyRet]
  have hprobe_seen1 : row1.retrans.probe_seen = row.retrans.probe_seen := by
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; change ready.retrans.probe_seen = _; rw [hreadyRet]
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; change ready.retrans.probe_seen = _; rw [hreadyRet]
  have hprobe_since1 : row1.retrans.probe_since = row.retrans.probe_since := by
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; change ready.retrans.probe_since = _; rw [hreadyRet]
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; change ready.retrans.probe_since = _; rw [hreadyRet]
  have hlast_send1 : row1.incarnation.last_send = row.incarnation.last_send := by
    have hreadyLastSend : ready.incarnation.last_send = row.incarnation.last_send := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hmarkedLastSend : marked.incarnation.last_send = row.incarnation.last_send := by
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact hreadyLastSend
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact hreadyLastSend
    rcases hidleCases with ⟨_, hrtoB⟩ | ⟨_, _, _, _, _, _, _, _, hrtoB⟩ <;>
      rw [hrow1Eq, hrtoB] <;> exact hmarkedLastSend
  have hest1 : (RttProofs.tcp row1.rtt).estimate = (RttProofs.tcp row.rtt).estimate := by
    have hrtt1 : row1.rtt = rowRto.rtt := by rw [hrow1Eq]
    have hrttReady : ready.rtt = row.rtt := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    rw [hrtt1, hest_rto, hrttReady]
  have hmss12 : row1.congestion.mss = row.congestion.mss := by rw [hwf.congestion]
  have hrep_eq : (row.reports.pending || s.reports_owed) = s.reports_owed := by
    cases hs : s.reports_owed
    · simp [hRel.host_queue.reports_owed_sound hs at_ row hslot]
    · simp
  have hadv_eq : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases hs : s.advice_owed
    · simp [hRel.host_queue.advice_owed_sound hs at_ row hslot]
    · simp
  have hrowRec1 : RowRecords (runsLaw laws) row1 inc' :=
    rowRecords_open_deferred_backoff (s := s)
      (by rw [hrep_eq, hadv_eq]; exact hS : SlotInv laws config key cs l clk
        (row.reports.pending || s.reports_owed)
        (row.retrans.negative_advice_owed || s.advice_owed) at_ row)
      hm0 ⟨hrec, hRowsPlus.reads hslot hlast, hRowsPlus.path hslot hlast, hRowsPlus.sack hslot hlast⟩
      hopen huna
      (TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
        (by
          have hO := hopen
          generalize row.state = st at hO ⊢
          cases st <;> first | exact False.elim hO | simp) hlast hm0)
      hdef hle hwf hfh1 hus1 hrtoCountAfter hest1 hmss12 hprobe_seen1 hlast_send1
      hprobe_since1 hisn1 armed hcount1' hcntAfter0 hadv1
  have hoffCs : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := fun n hn => by
    simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn
  have hRecs1 : RecordsInv laws installed cs' :=
    recordsInv_of_slotUpdate hRecs hup hslot hoffCs (fun _ => by
      have hid := recordId_of_gen (i := at_) hwf.generation
      have hlast_nm : (cs' nm).getLast? = some inc' := by
        simp [cs', TcpLayerTopTimersTickReads.csAppend,
          TcpLayerTopTimersTickReads.extendMany, inc', Inc.appendOwn]
      exact ⟨fun c hc => by
        rw [hid, hlast_nm] at hc
        obtain rfl := Option.some.inj hc
        exact hrowRec1,
        SavedEst.of_not_synReceived (hwf.state ▸ isOpenDataState_ne_synReceived hopen)⟩)
  have hPlus1 : TcpTopInvPlus mem laws config key installed (l ++ es) h :=
    ⟨keptRel.kept, keptRel.clock_inv, keptRel.host_queue,
      ⟨cs', reads', ⟨rows', hRecs1⟩, nb', due'⟩, keptRel.no_wire_close, keptRel.no_rtt_cleared, keptRel.open_first⟩
  have htickOut : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row clk false installed :=
    TcpLayerTopTimersTickRelOut.tick_row_out_of_due hslot hmut (Or.inl hdue) hdispatch (Or.inl hwf.state)
      ⟨es, keptRel, hatNow, hownEs⟩ htick
  exact ⟨rfl, htickOut, hslot_after, hwf.state, es, cs', hatNow, hownEs, onTime',
    hPlus1, reads', ⟨rows', hRecs1⟩, nb', due', hoffCs⟩

end OpenDueTickPlus

end TcpLayerTopDataArriveDuePlus
