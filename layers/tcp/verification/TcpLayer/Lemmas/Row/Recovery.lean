import TcpLayer.Lemmas.Row.Recovery.Base
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
/-! # Loss-recovery facts of a live row: the frames and producers

The frames and producers of `RowRecovery` (`TcpLayerTopRowRecoveryBase` has the record and the
log facts): the quiet frame, the retransmission timeout, rows with nothing outstanding, an
arrival, a sent segment, a first segment handed to the layer below, the reaction frame and the
tail frame. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- Quiet entries preserve the active episode and the row's open recovery rounds. -/
theorem specRound_append_quiet {Bf Rn : Type} {row after : conn.Conn Bf Rn}
    {inc next : Inc Msg} {es : List (Entry Msg)}
    (prior : SpecRound row inc)
    (fourBefore : HasFourTuple after.state → HasFourTuple row.state)
    (recovery : after.congestion.recovery = row.congestion.recovery)
    (repair : after.congestion.repair = row.congestion.repair)
    (una : after.send.una = row.send.una)
    (cold : RoundColdKept row after)
    (resend : after.incarnation.resend = row.incarnation.resend)
    (agreement : next.agreed = inc.agreed)
    (history : entries next.log = entries inc.log ++ es) (quiet : ∀ e ∈ es, Quiet e) :
    SpecRound after next := by
  refine specRound_append_kept prior fourBefore recovery repair una cold resend agreement history
    ?_ ?_ (fun e member => (quiet e member).not_sent)
  · intro newEstablished
    change established next.agreed (proj (entries next.log)) = true at newEstablished
    rwa [agreement, history, established_append_quiet inc.agreed (entries inc.log) es quiet] at newEstablished
  · intro episode
    rwa [agreement, history, append_quiet_of_snoc (lossEpisode inc.agreed)
      (lossEpisode_snoc_quiet inc.agreed) (entries inc.log) es quiet] at episode

/-- Refusing a first hand-off adds no send and keeps the episode's open rounds. -/
theorem specRound_lowerDeferred {Bf Rn : Type} {row after : conn.Conn Bf Rn}
    {inc next : Inc Msg} {t : Nat} {y : UInt32} {syn : Bool}
    (prior : SpecRound row inc)
    (fourBefore : HasFourTuple after.state → HasFourTuple row.state)
    (recovery : after.congestion.recovery = row.congestion.recovery)
    (repair : after.congestion.repair = row.congestion.repair)
    (una : after.send.una = row.send.una)
    (cold : RoundColdKept row after)
    (resend : after.incarnation.resend = row.incarnation.resend)
    (agreement : next.agreed = inc.agreed)
    (history : entries next.log = entries inc.log ++ [.lowerDeferred t y syn]) :
    SpecRound after next := by
  refine specRound_append_kept prior fourBefore recovery repair una cold resend agreement history
    ?_ ?_ ?_
  · intro newEstablished
    change established next.agreed (proj (entries next.log)) = true at newEstablished
    rw [agreement, history] at newEstablished
    change established inc.agreed (proj (entries inc.log)) = true
    unfold proj at newEstablished ⊢
    rw [List.filterMap_append] at newEstablished
    simpa only [List.filterMap_cons, Entry.event?, List.filterMap_nil, List.append_nil] using newEstablished
  · intro episode
    rwa [agreement, history, lossEpisode_snoc_lowerDeferred] at episode
  · intro e member tx more
    obtain rfl := List.mem_singleton.mp member
    intro impossible
    cases impossible

/-- **The quiet frame.** A step that keeps the row fields the record reads
and appends only quiet entries to the incarnation's log keeps the record. -/
theorem RowRecovery.append_quiet {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (next : row'.send.next = row.send.next)
    (recover : row'.congestion.recover = row.congestion.recover)
    (limited : row'.send_cold.limited_sent = row.send_cold.limited_sent)
    (since : row'.retrans.retry_since = row.retrans.retry_since)
    (count : row'.retrans.retransmissions = row.retrans.retransmissions)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ es) (quiet : ∀ e ∈ es, Quiet e)
    (synSent : row'.state = .SynSent → row.state = .SynSent)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (karnUnsampled : KarnUnsampled row inc → KarnUnsampled row' inc')
    (rtoEst : RtoEst row inc → RtoEst row' inc')
    (lastSend : LastSendLe row inc → LastSendLe row' inc')
    (origin : DeferredOriginRowInv row inc → DeferredOriginRowInv row' inc')
    (sinceFar : UnaSinceFar row → UnaSinceFar row')
    (flightCover : FlightCover row inc → FlightCover row' inc')
    (resentEnd : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (fastGate : FastGate row inc → FastGate row' inc')
    (fin : row'.send.fin = row.send.fin := by rr_keep)
    (rxt : row'.send_cold.rxt = row.send_cold.rxt := by rr_keep)
    (resend : row'.incarnation.resend = row.incarnation.resend := by rr_keep)
    (roundCold : RoundColdKept row row' := by
      exact ⟨by rr_keep, by rr_keep, by rr_keep, by rr_keep, by rr_keep⟩)
    (repair : row'.congestion.repair = row.congestion.repair := by rr_keep)
    (advisedKept : (row'.send.una.val < row'.send.max.val ∨ row'.retrans.first_handoff = .Deferred) →
      row'.retrans.r1_advised = true → row'.settings.reports = .On →
      row.retrans.r1_advised = true ∧ row.settings.reports = .On := by rr_adv)
    (window : row'.send.window = row.send.window := by rr_keep)
    (probeSince : row'.retrans.probe_since = row.retrans.probe_since := by rr_keep)
    (answered : row'.probe_answered = row.probe_answered := by rr_keep)
    (iwRow : TcpLayerTopRowIwCount.IwCount row inc' → TcpLayerTopRowIwCount.IwCount row' inc' := by iw_row)
    (ltRow : TcpLayerTopRowIwCount.LtCredit row inc' → TcpLayerTopRowIwCount.LtCredit row' inc' := by lt_row) :
    RowRecovery row' inc' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, karnUnsampled h.karn_unsampled, rtoEst h.rto_est_sync,
    lastSend h.last_send_sync, fun f => origin (h.deferred_origin (four f)),
    sinceFar h.una_since_far, flightCover h.flight_cover,
    h.resent_sync.append_quiet four iss una smax resentEnd recovery agreed log quiet,
    DupIdle.of_same h.dup_idle four una smax (Or.inl (by
      rw [agreed, log, append_quiet_of_snoc _ (dupAcks_snoc_quiet inc.agreed) _ _ quiet])), fastGate h.fast_gate,
    h.go_back.of_step_quiet (fun hf hlt _ => ⟨four hf, by rw [← next, ← smax]; exact hlt,
        Nat.le_of_eq (by rw [una]), Nat.le_of_eq (by rw [next])⟩) agreed es log
      (fun e he t => (quiet e he).2.1 t),
    h.go_back_pending.of_step (fun hf _ => ⟨four hf, Nat.le_of_eq (by rw [next]),
        Nat.le_of_eq (by rw [smax]), iss, Nat.le_of_eq (by rw [una])⟩) agreed es log
      (fun e he => (quiet e he).not_sent)
      (fun hs => by
        change (ourSyns (proj (entries inc'.log))).any (·.isSynAck) = false
        rw [log, append_quiet_of_snoc (fun tr => ourSyns (proj tr))
          (fun tr e q => ourSyns_snoc_quiet tr e q) _ _ quiet]
        exact hs),
    (h.rxt_high.of_step four una (Nat.le_of_eq (by rw [smax]))
      (fun p hp => by rw [fin]; exact hp) rxt).append_nosent agreed es
      log (fun e he => (quiet e he).not_sent),
    h.lost_owed.of_same four una smax resend recovery,
    specRound_append_quiet h.spec_round four recovery repair una roundCold resend agreed log quiet,
    h.r1.append_quiet four iss una smax next recover recovery handoff agreed log quiet advisedKept
      (fun c => c.of_same four iss una smax handoff window probeSince answered count),
    iwRow (h.iw_count.of_log (iwLogKept_append_quiet agreed log quiet)),
    ltRow (h.lt_credit.of_log (ltLogKept_append_quiet agreed log quiet))⟩
  · intro hf hsyn
    rw [agreed, log, append_quiet_of_snoc _ (newRenoRecoveryEnd_snoc_quiet inc.agreed) _ _ quiet,
      una, smax, recover, recovery]
    rw [iss, smax] at hsyn
    exact h.newreno_sync (four hf) hsyn
  · intro hf hest hep hdup
    change established inc'.agreed (proj (entries inc'.log)) = true at hest
    rw [agreed, log, established_append_quiet _ _ _ quiet] at hest
    rw [agreed, log, append_quiet_of_snoc _ (lossEpisode_snoc_quiet inc.agreed) _ _ quiet] at hep
    rw [agreed, log, append_quiet_of_snoc _ (dupAcks_snoc_quiet inc.agreed) _ _ quiet] at hdup
    rw [agreed, log, append_quiet_of_snoc _ (limitedSent_snoc_quiet inc.agreed) _ _ quiet, limited]
    exact h.limited_sync (four hf) hest hep hdup
  · intro hf hflight
    rw [una, smax] at hflight
    obtain ⟨hpos, hsince, hcount⟩ := h.retrans_origin_sync (four hf) hflight
    obtain ⟨p1, p2, p3⟩ := rto_append_quiet inc.agreed (entries inc.log) es quiet _ hpos
    rw [agreed, log, una, since, count, p1, p2, p3]
    exact ⟨rfl, hsince, hcount⟩
  · intro hf hsyn rp hrp
    rw [agreed, log, append_quiet_of_snoc _ (rtoRecoveryPoint_snoc_quiet inc.agreed) _ _ quiet]
      at hrp
    rw [una, smax, recover]
    rw [iss, smax] at hsyn
    exact h.rto_sync (four hf) hsyn rp hrp
  · intro hf hidle
    rw [una, smax] at hidle
    obtain ⟨hdef, hnone⟩ := h.handoff_sync (four hf) hidle
    have hd : deferredRtoOrigin inc'.agreed (entries inc'.log) =
        deferredRtoOrigin inc.agreed (entries inc.log) := by
      rw [agreed, log, append_quiet_of_snoc _ (deferredRtoOrigin_snoc_quiet inc.agreed) _ _ quiet]
    rw [handoff, hd, una, since, count]
    refine ⟨fun held => ?_, hnone⟩
    obtain ⟨o, ho, hseq, htime, hpos, hcount⟩ := hdef held
    obtain ⟨p1, _, p3⟩ := rto_append_quiet inc.agreed (entries inc.log) es quiet _ hpos
    rw [agreed, log, p1, p3]
    exact ⟨o, ho, hseq, htime, rfl, hcount⟩
  · intro hst hsyns
    have hs : ourSyns inc'.proto = ourSyns inc.proto := by
      change ourSyns (proj (entries inc'.log)) = ourSyns (proj (entries inc.log))
      rw [log, append_quiet_of_snoc (fun tr => ourSyns (proj tr)) ourSyns_snoc_quiet _ _ quiet]
    rw [hs] at hsyns
    rw [recovery]
    exact h.syn_resent_timeout (synSent hst) hsyns

/-- A retransmission timeout ends every open recovery round. -/
theorem specRound_of_rto {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {es : List (Entry Msg)}
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .timerExpired t :: es)
    (quiet : ∀ e ∈ es, Quiet e) : SpecRound row inc' := by
  intro _ _ episode _
  have noEpisode := lossEpisode_fst_snoc_timer inc.agreed (entries inc.log) t
  have tail := append_quiet_of_snoc (lossEpisode inc.agreed)
    (lossEpisode_snoc_quiet inc.agreed) (entries inc.log ++ [.timerExpired t]) es quiet
  have history : entries inc'.log = (entries inc.log ++ [.timerExpired t]) ++ es := by
    rw [log]
    simp
  rw [agreed, history, tail, noEpisode] at episode
  cases episode

/-- **A retransmission timeout with data outstanding.** The native backoff
(`congestion::timeout` / `cubic_timeout`) sets `recover` to SND.MAX - 1 and
keeps SND.UNA, SND.MAX and the stall's start; its count is the counted
expiries of the stall (`BackoffRetry`'s first conjunct for the new count).
The log gains the expiry and then quiet entries (congestion record,
`cwndReduced`, negative advice, the R1 report). -/
theorem RowRecovery.backoff {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hout : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val))
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (flightLe : row.send.max.val - row.send.una.val ≤ 1073741826)
    (recover : row'.congestion.recover.val + 1 = row.send.max.val)
    (since : row'.retrans.retry_since = row.retrans.retry_since)
    (count : row'.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired t])
        (UInt32.ofNat row.send.una.val)) U8.max)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .timerExpired t :: es)
    (quiet : ∀ e ∈ es, Quiet e) (flight : row.send.una.val < row.send.max.val)
    (rewind : row'.send.next.val = row'.send.una.val)
    (timeout : row'.state = .SynSent → row'.congestion.recovery = .Timeout)
    (rtoEst : RtoEst row inc → RtoEst row' inc')
    (lastSend : LastSendLe row inc → LastSendLe row' inc')
    (origin : DeferredOriginRowInv row inc → DeferredOriginRowInv row' inc')
    (sinceFar : UnaSinceFar row → UnaSinceFar row')
    (flightCover : FlightCover row inc → FlightCover row' inc')
    (resent : ResentSync row inc → ResentSync row' inc')
    (fastGate : FastGate row inc → FastGate row' inc')
    (notLost : row'.incarnation.resend ≠ .Lost) (r1 : R1Row row' inc')
    (iwCount : TcpLayerTopRowIwCount.IwCount row inc → TcpLayerTopRowIwCount.IwCount row' inc')
    (ltCredit : TcpLayerTopRowIwCount.LtCredit row inc → TcpLayerTopRowIwCount.LtCredit row' inc') :
    RowRecovery row' inc' := by
  have hlog : entries inc'.log = (entries inc.log ++ [.timerExpired t]) ++ es := by
    rw [log]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, karnUnsampled_of_timeout hlog quiet, rtoEst h.rto_est_sync,
    lastSend h.last_send_sync, fun f => origin (h.deferred_origin (four' f)),
    sinceFar h.una_since_far, flightCover h.flight_cover, resent h.resent_sync,
    dupIdle_of_zero (by
      rw [agreed, hlog, append_quiet_of_snoc _ (dupAcks_snoc_quiet inc.agreed) _ _ quiet,
        dupAcks_snoc_timer_zero]), fastGate h.fast_gate,
    GoBackCover.of_caught (Nat.le_of_eq rewind),
    GoBackPending.of_rewind hlog quiet agreed hout hnxt una smax rewind flightLe,
    RxtHigh.of_noEp (by
      rw [agreed, hlog, append_quiet_of_snoc _ (lossEpisode_snoc_quiet inc.agreed) _ _ quiet]
      exact lossEpisode_fst_snoc_timer _ _ _),
    LostFast.of_not_lost notLost, specRound_of_rto agreed log quiet, r1, iwCount h.iw_count, ltCredit h.lt_credit⟩
  · intro _ _
    have hend : newRenoRecoveryEnd inc'.agreed (entries inc'.log) =
        some (UInt32.ofNat row.send.max.val) := by
      rw [agreed, hlog,
        append_quiet_of_snoc _ (newRenoRecoveryEnd_snoc_quiet inc.agreed) _ _ quiet,
        newRenoRecoveryEnd_snoc_timer]
      change (if (earliestOutstanding inc.agreed inc.proto).isSome then
        some (sndState inc.agreed inc.proto).nxt else _) = _
      rw [hout, hnxt]
      simp
    rw [hend, una, smax, recover]
    refine ⟨fun e he => ?_, fun he => by cases he⟩
    cases he
    exact ⟨rfl, Nat.le_of_lt flight, Or.inl (Nat.le_refl _)⟩
  · intro _ _ _ _
    rw [agreed, hlog, append_quiet_of_snoc _ (limitedSent_snoc_quiet inc.agreed) _ _ quiet,
      limitedSent_snoc_timer]
    exact Nat.zero_le _
  · intro hf _
    obtain ⟨hpos, hsince, _⟩ := h.retrans_origin_sync (four' hf) flight
    have hpos1 : earliestRtoPosition inc.agreed (entries inc.log ++ [.timerExpired t]) =
        some (UInt32.ofNat row.send.una.val) := by
      rw [earliestRtoPosition_snoc_timer, hpos]
    obtain ⟨p1, p2, p3⟩ := rto_append_quiet inc.agreed _ es quiet _ hpos1
    rw [agreed, hlog, una, since, p1, p2, p3,
      ordinaryRtoStallSince_snoc_timer inc.agreed _ t _ hpos]
    exact ⟨rfl, hsince, count⟩
  · intro hf hsyn rp hrp
    rw [iss, smax] at hsyn
    have hold := h.rto_sync (four' hf) hsyn
    have hpt : rtoRecoveryPoint inc'.agreed (entries inc'.log) =
        some (UInt32.ofNat row.send.max.val) := by
      rw [agreed, hlog,
        append_quiet_of_snoc _ (rtoRecoveryPoint_snoc_quiet inc.agreed) _ _ quiet,
        rtoRecoveryPoint_snoc_timer]
      have hout' : earliestOutstanding inc.agreed (proj (entries inc.log)) =
          some (UInt32.ofNat row.send.una.val) := hout
      have hnxt' : (sndState inc.agreed (proj (entries inc.log))).nxt =
          UInt32.ofNat row.send.max.val := hnxt
      rw [hout', hnxt', ite_eq_left_of_eq_true _ _ (eq_true Option.isSome_some)]
      cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
      | none => rfl
      | some r0 =>
        dsimp only
        obtain ⟨hr0e, h1, h2⟩ := hold r0 hr0
        by_cases hlt : lt32 r0 (UInt32.ofNat row.send.max.val) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
          by_cases heq : row.congestion.recover.val + 1 = row.send.max.val
          · rw [hr0e, heq]
          · exact absurd (by rw [hr0e]; exact lt32_ofNat (by omega) (by omega)) hlt
    rw [hpt] at hrp
    cases hrp
    rw [una, smax, recover]
    exact ⟨rfl, by omega, Nat.le_refl _⟩
  · intro _ hidle
    rw [una, smax] at hidle
    exact absurd (congrArg UScalar.val hidle) (Nat.ne_of_lt flight)
  · intro hss _
    exact timeout hss

/-- The fields of `RowRecovery` that "nothing outstanding" does not give. `RowRecovery.of_idle`
gives the rest. -/
structure IdleFields {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  newreno_sync : HasFourTuple row.state → row.send.iss.val < row.send.max.val →
    (∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      e = UInt32.ofNat (row.congestion.recover.val + 1) ∧
      row.send.una.val ≤ row.congestion.recover.val + 1 ∧
      (row.congestion.recover.val + 1 ≤ row.send.max.val ∨
        (row.send.una.val = row.send.max.val ∧ row.congestion.recover.val = row.send.una.val ∧
          row.congestion.recovery ≠ .Fast))) ∧
    (newRenoRecoveryEnd inc.agreed (entries inc.log) = none →
      row.congestion.recover.val + 1 < row.send.una.val)
  limited_sync : HasFourTuple row.state → established inc.agreed inc.proto = true →
    (lossEpisode inc.agreed (entries inc.log)).1 = none →
    dupAcks inc.agreed (entries inc.log) < 3 →
    limitedSent inc.agreed (entries inc.log) ≤ row.send_cold.limited_sent.val
  rto_sync : HasFourTuple row.state → row.send.iss.val < row.send.max.val →
    ∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
      rp = UInt32.ofNat (row.congestion.recover.val + 1) ∧
      row.send.una.val ≤ row.congestion.recover.val ∧
      row.congestion.recover.val + 1 ≤ row.send.max.val
  handoff_sync : HasFourTuple row.state → row.send.una = row.send.max →
    (row.retrans.first_handoff = .Deferred →
      ∃ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o ∧
        o.seq = UInt32.ofNat row.send.una.val ∧ o.time = row.retrans.retry_since.val ∧
        earliestRtoPosition inc.agreed (entries inc.log) = some (UInt32.ofNat row.send.una.val) ∧
        row.retrans.retransmissions.val =
          min (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val))
            U8.max) ∧
    (row.retrans.first_handoff = .None → deferredRtoOrigin inc.agreed (entries inc.log) = none)
  syn_resent_timeout : row.state = .SynSent →
    1 < ((ourSyns inc.proto).filter (·.isInitialSyn)).length →
    row.congestion.recovery = .Timeout
  karn_unsampled : KarnUnsampled row inc
  rto_est_sync : RtoEst row inc
  last_send_sync : LastSendLe row inc
  deferred_origin : HasFourTuple row.state → DeferredOriginRowInv row inc
  una_since_far : UnaSinceFar row
  resent_sync : ResentSync row inc
  dup_idle : DupIdle row inc
  fast_gate : FastGate row inc
  spec_round : SpecRound row inc
  iw_count : TcpLayerTopRowIwCount.IwCount row inc
  lt_credit : TcpLayerTopRowIwCount.LtCredit row inc
  r1 : HasFourTuple row.state → R1Row row inc

/-- **A row with nothing outstanding** (SND.MAX at or below SND.UNA). Every clause about the
outstanding range holds with nothing in it: the RTO origin, the flight cover, the go-back
ranges, HighRxt and the lost-segment resend. The rest come from `IdleFields`. Every full
construction of an idle row goes through here, so a new field that holds with nothing
outstanding is proved once, in this theorem. -/
theorem RowRecovery.of_idle {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (idle : row.send.max.val ≤ row.send.una.val) (h : IdleFields row inc) :
    RowRecovery row inc :=
  ⟨h.newreno_sync, h.limited_sync, fun _ flight => absurd (Nat.lt_of_lt_of_le flight idle)
    (Nat.lt_irrefl _), h.rto_sync, h.handoff_sync, h.syn_resent_timeout, h.karn_unsampled,
    h.rto_est_sync, h.last_send_sync, h.deferred_origin, h.una_since_far, flightCover_of_idle idle,
    h.resent_sync, h.dup_idle, h.fast_gate, GoBackCover.of_idle idle, GoBackPending.of_idle idle,
    RxtHigh.of_idle idle, LostFast.of_idle idle, h.spec_round, by
      by_cases four : HasFourTuple row.state
      · exact h.r1 four
      · exact R1Row.of_not_four four, h.iw_count, h.lt_credit⟩

/-- **A row before its SYN is sent.** No Limited Transmit octets, nothing
outstanding, no first segment held below TCP: a fresh OPEN, a LISTEN row. -/
theorem RowRecovery.of_presyn {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (nosyn : row.send.max.val ≤ row.send.iss.val)
    (limited : limitedSent inc.agreed (entries inc.log) = 0)
    (idle : row.send.max.val ≤ row.send.una.val)
    (handoff : row.retrans.first_handoff = .None)
    (noOrigin : deferredRtoOrigin inc.agreed (entries inc.log) = none)
    (once : ((ourSyns inc.proto).filter (·.isInitialSyn)).length ≤ 1)
    (karnUnsampled : KarnUnsampled row inc) (rtoEst : RtoEst row inc) (lastSend : LastSendLe row inc)
    (origin : DeferredOriginRowInv row inc)
    (sinceFar : UnaSinceFar row) (resent : ResentSync row inc) (dup : DupIdle row inc)
    (fast : FastGate row inc) (rounds : SpecRound row inc)
    (flight : earliestOutstanding inc.agreed inc.proto = none)
    (notEst : established inc.agreed inc.proto = false) :
    RowRecovery row inc :=
  RowRecovery.of_idle idle
    { newreno_sync := fun _ syn => by omega
      limited_sync := fun _ _ _ _ => by rw [limited]; exact Nat.zero_le _
      rto_sync := fun _ syn => by omega
      handoff_sync := fun _ _ => by
        rw [handoff]
        exact ⟨fun held => (by cases held), fun _ => noOrigin⟩
      syn_resent_timeout := fun _ more => by omega
      karn_unsampled := karnUnsampled
      rto_est_sync := rtoEst
      last_send_sync := lastSend
      deferred_origin := fun _ => origin
      una_since_far := sinceFar
      resent_sync := resent
      dup_idle := dup
      fast_gate := fast
      spec_round := rounds
      r1 := fun _ => R1Row.of_idle idle handoff flight noOrigin
      iw_count := fun _ _ e => absurd e (by rw [notEst]; simp)
      lt_credit := fun _ _ e => absurd e (by rw [notEst]; simp) }

/-! ## A received segment -/

theorem proj_snoc_received (tr : List (Entry Msg)) (x : Rx) (m : RecvMore) :
    proj (tr ++ [.received x m]) = proj tr ++ [.received x] := by
  unfold proj
  rw [List.filterMap_append]
  simp [Entry.event?]

/-- **A received segment that moves no send variable** (not processed), then a
tail that keeps the timer-resent observer and the sending state (quiet entries,
a quiet `<RST>` reply): the timeout bit is kept, and the positions the log still
has outstanding keep their resend marks. -/
theorem ResentSync.received_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : ResentSync row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (resentEnd : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (recovery : row'.congestion.recovery = .Timeout ↔ row.congestion.recovery = .Timeout)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es)
    (tailPositions : ∀ y, timerResentPosition inc.agreed ((entries inc.log ++ [.received x m]) ++ es) y =
      timerResentPosition inc.agreed (entries inc.log ++ [.received x m]) y)
    (tailSnd : sndState inc.agreed (proj ((entries inc.log ++ [.received x m]) ++ es)) =
      sndState inc.agreed (proj (entries inc.log ++ [.received x m])))
    (hout : ∀ y, outstanding (sndState inc.agreed (proj (entries inc.log) ++ [.received x])) y =
      outstanding (sndState inc.agreed (proj (entries inc.log))) y)
    (noAck : acksNew inc.agreed (proj (entries inc.log)) x = false) :
    ResentSync row' inc' := by
  intro hf
  obtain ⟨range, bound, unsent, bit, flight⟩ := h (four hf)
  have snd : ∀ y, outstanding (sndState inc'.agreed inc'.proto) y =
      outstanding (sndState inc.agreed inc.proto) y := fun y => by
    change outstanding (sndState inc'.agreed (proj (entries inc'.log))) y =
      outstanding (sndState inc.agreed (proj (entries inc.log))) y
    rw [agreed, log, tailSnd, proj_snoc_received, hout]
  have hpos : ∀ y, timerResentPosition inc'.agreed (entries inc'.log) y =
      ((timerResentPosition inc.agreed (entries inc.log) y).1,
        (timerResentPosition inc.agreed (entries inc.log) y).2 &&
          outstanding (sndState inc.agreed (proj (entries inc.log))) y) := fun y => by
    rw [agreed, log, tailPositions, TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
    dsimp only
    rw [hout, noAck]
    simp
  refine ⟨fun pos start finish live => ?_, ?_, ?_, ?_, ?_⟩
  · rw [snd] at live
    rw [hpos, resentEnd]
    rw [una] at start
    rw [smax] at finish
    show ((timerResentPosition inc.agreed (entries inc.log) (UInt32.ofNat pos)).2 &&
      outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat pos)) = _
    rw [live, Bool.and_true]
    exact range pos start finish live
  · rw [resentEnd, smax]; exact bound
  · rw [resentEnd, smax, iss]; exact unsent
  · rw [hpos]; exact bit.trans recovery.symm
  · intro t; rw [una, smax]; exact flight (recovery.mp t)


/-- An entry an arrival's reaction appends after the received segment: a
quiet entry or the loss detection of a fast retransmit or SACK entry. -/
def Reaction (e : Entry Msg) : Prop := Quiet e ∨ ∃ t y, e = .lossDetected t y

/-- A reaction entry keeps the sending state: it is no protocol event, or a
`cwndReduced`. -/
theorem sndState_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : sndState a (proj (tr ++ [e])) = sndState a (proj tr) := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact sndState_snoc_quiet a tr e q
  · rw [proj_snoc_none tr _ rfl]

/-- NewReno's recovery end over a run of reaction entries: unchanged, or a
loss detection in the run opened an episode and moved it to SND.NXT. -/
theorem newRenoRecoveryEnd_append_reaction (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) :
    newRenoRecoveryEnd a (tr ++ es) = newRenoRecoveryEnd a tr ∨
      ((∃ t y, Entry.lossDetected t y ∈ es) ∧
        newRenoRecoveryEnd a (tr ++ es) = some (sndState a (proj tr)).nxt) := by
  induction es generalizing tr with
  | nil => exact Or.inl (by simp)
  | cons e es ih =>
    have qe := q e List.mem_cons_self
    have hs := sndState_snoc_reaction a tr e qe
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    have hstep : newRenoRecoveryEnd a (tr ++ [e]) = newRenoRecoveryEnd a tr ∨
        ((∃ t y, e = Entry.lossDetected t y) ∧
          newRenoRecoveryEnd a (tr ++ [e]) = some (sndState a (proj tr)).nxt) := by
      rcases qe with qq | ⟨t, y, rfl⟩
      · exact Or.inl (newRenoRecoveryEnd_snoc_quiet a tr e qq)
      · have hv : newRenoRecoveryEnd a (tr ++ [.lossDetected t y]) =
            if (lossEpisode a tr).1.isNone then some (sndState a (proj tr)).nxt
            else newRenoRecoveryEnd a tr := by
          unfold newRenoRecoveryEnd
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases he : (lossEpisode a tr).1.isNone = true
        · exact Or.inr ⟨⟨t, y, rfl⟩, by rw [hv, ite_eq_left_of_eq_true _ _ (eq_true he)]⟩
        · exact Or.inl (by rw [hv, ite_eq_right_of_eq_false _ _ (eq_false he)])
    rcases ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx)) with h1 | ⟨⟨t, y, hm⟩, h1⟩
    · rw [h1]
      rcases hstep with h2 | ⟨⟨t, y, rfl⟩, h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨⟨t, y, List.mem_cons_self⟩, h2⟩
    · rw [hs] at h1
      exact Or.inr ⟨⟨t, y, List.mem_cons_of_mem e hm⟩, h1⟩

theorem append_reaction_of_snoc {β : Type} (f : List (Entry Msg) → β)
    (hsnoc : ∀ tr e, Reaction e → f (tr ++ [e]) = f tr) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) : f (tr ++ es) = f tr := by
  induction es generalizing tr with
  | nil => simp
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp,
      ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx)),
      hsnoc tr e (q e List.mem_cons_self)]

theorem newRenoRecoveryEnd_snoc_received (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore) :
    newRenoRecoveryEnd a (tr ++ [.received x m]) =
      if acksNew a (proj tr) x then
        match newRenoRecoveryEnd a tr with
        | some e =>
          if lt32 e (sndState a (proj tr ++ [.received x])).una then none
          else newRenoRecoveryEnd a tr
        | none => none
      else if (newRenoRecoveryEnd a tr).isNone && (lossEpisode a tr).1.isNone &&
          isDuplicateAck a (proj tr) x && decide (dupAcks a tr = 2) then
        some (sndState a (proj tr)).nxt
      else newRenoRecoveryEnd a tr := by
  unfold newRenoRecoveryEnd
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  all_goals rfl

/-- Advancing SND.UNA ends the old retransmission stall and starts with no timeout count. -/
theorem timeouts_snoc_advancing_ack (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore) (y : UInt32) (advance : acksNew a (proj tr) x = true) :
    retransmissionTimeouts a (tr ++ [.received x m]) y = 0 := by
  let before := sndState a (proj tr)
  let after := sndState a (proj tr ++ [.received x])
  have moved : before.una ≠ after.una := by
    intro same
    change lt32 before.una after.una = true at advance
    rw [← same, TcpProtoSpec.SendStream.lt32_self] at advance
    cases advance
  have outstandingBefore : earliestOutstanding a (proj tr) = some before.una := by
    have step : after = sndStep a before (proj tr, .received x) :=
      TcpLayerTopDataUserHelpers.sndState_snoc _ _ _
    obtain ⟨iss, different⟩ : before.iss.isSome = true ∧ before.una ≠ before.nxt := by
      simp only [sndStep] at step
      split at step
      · rename_i receivedAck
        simp only [Bool.and_eq_true] at receivedAck
        have iss := receivedAck.2
        refine ⟨iss, fun same => ?_⟩
        have ackLe : (lt32 before.una x.seg.header.ack && le32 x.seg.header.ack before.nxt) = false := by
          rw [← same]
          cases lt : lt32 before.una x.seg.header.ack
          · rfl
          · have different : x.seg.header.ack ≠ before.una := by
              intro equal
              rw [equal, TcpProtoSpec.SendStream.lt32_self] at lt
              cases lt
            have reverse := TcpProtoSpec.SendStream.lt32_of_le32
              (show le32 before.una x.seg.header.ack = true by simp [le32, lt])
            simp [le32, reverse, different]
        apply moved
        rw [step]
        simp [ackLe]
      · exact (moved (by rw [step]; split <;> rfl)).elim
    unfold earliestOutstanding
    simp [before, iss, different]
  have differentOutstanding :
      earliestOutstanding a (proj (tr ++ [.received x m])) ≠ some before.una := by
    rw [proj_snoc_received]
    unfold earliestOutstanding
    dsimp only
    split
    · exact fun equal => moved (Option.some.inj equal).symm
    · simp
  have noDeferred : deferredRtoOrigin a (tr ++ [.received x m]) = none := by
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [outstandingBefore, differentOutstanding]
  have noOld (atNew : earliestRtoPosition a (tr ++ [.received x m]) = some y) :
      earliestRtoPosition a tr ≠ some y := by
    intro atOld
    have same : y = before.una := by
      unfold earliestRtoPosition at atOld
      rw [outstandingBefore] at atOld
      exact (Option.some.inj atOld).symm
    subst y
    unfold earliestRtoPosition at atNew
    rw [noDeferred] at atNew
    exact differentOutstanding (by simpa using atNew)
  by_cases atNew : earliestRtoPosition a (tr ++ [.received x m]) = some y
  · simp [retransmissionTimeouts_snoc_received, atNew,
      retransmissionTimeouts_of_no_position _ _ _ (noOld atNew)]
  · simp [retransmissionTimeouts_snoc_received, atNew]

/-- **NewReno's recovery end across an arrival.** The native ACK processing
keeps ISS and SND.MAX and moves SND.UNA forward with the spec's (within the
flight bound). Native `recover` moves (to SND.MAX - 1) exactly when the spec
end moves to SND.MAX: on the spec's fast retransmit entry test (`enter`), on
a loss detection that opens an episode (`loss`), and otherwise not
(`recover`). -/
theorem newreno_sync_received {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una =
      UInt32.ofNat row'.send.una.val)
    (hnxt : (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat row.send.max.val)
    (hnxt' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val)
    (mono : row.send.una.val ≤ row'.send.una.val) (una_le : row'.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (iss : row'.send.iss = row.send.iss) (smax : row'.send.max = row.send.max)
    (recover : row'.congestion.recover = row.congestion.recover ∨
      (row'.congestion.recover.val + 1 = row.send.max.val ∧
        newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val)))
    (enter : newRenoRecoveryEnd inc.agreed (entries inc.log) = none →
      (lossEpisode inc.agreed (entries inc.log)).1 = none →
      isDuplicateAck inc.agreed (proj (entries inc.log)) x = true →
      dupAcks inc.agreed (entries inc.log) = 2 →
      row'.congestion.recover.val + 1 = row.send.max.val)
    (loss : (∃ t y, Entry.lossDetected t y ∈ es) →
      newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val) →
      row'.congestion.recover.val + 1 = row.send.max.val)
    (fastKeep : row.send.una.val = row.send.max.val → row'.congestion.recovery = .Fast →
      row.congestion.recovery = .Fast ∨ row'.congestion.recover.val + 1 = row.send.max.val)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        (row'.congestion.recover.val + 1 ≤ row'.send.max.val ∨
          (row'.send.una.val = row'.send.max.val ∧ row'.congestion.recover.val = row'.send.una.val ∧
            row'.congestion.recovery ≠ .Fast))) ∧
      (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val) := by
  intro hf hsyn
  rw [iss, smax] at hsyn
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  obtain ⟨hold, holdNone⟩ := h.newreno_sync (four' hf) hsyn
  rw [smax]
  -- the value the end has after the arrival and its reactions
  have hfinal := newRenoRecoveryEnd_append_reaction inc.agreed (entries inc.log ++ [.received x m])
    es react
  rw [proj_snoc_received, hnxt'] at hfinal
  rw [← agreed, ← hlog] at hfinal
  -- an end that moved to SND.MAX moved native `recover` with it
  have atMax : newRenoRecoveryEnd inc'.agreed (entries inc'.log) =
      some (UInt32.ofNat row.send.max.val) → row'.congestion.recover.val + 1 = row.send.max.val →
      (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        (row'.congestion.recover.val + 1 ≤ row.send.max.val ∨
          (row'.send.una.val = row.send.max.val ∧ row'.congestion.recover.val = row'.send.una.val ∧
            row'.congestion.recovery ≠ .Fast))) ∧
      (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val) := by
    intro hend hr
    rw [hend, hr]
    refine ⟨fun e he => ?_, fun he => by cases he⟩
    cases he
    exact ⟨rfl, una_le, Or.inl (Nat.le_refl _)⟩
  rcases hfinal with hsame | ⟨hl, hmoved⟩
  swap
  · exact atMax hmoved (loss hl hmoved)
  rcases recover with hr | ⟨hr, hend⟩
  swap
  · exact atMax hend hr
  rw [hr, hsame, agreed, newRenoRecoveryEnd_snoc_received]
  by_cases hack : acksNew inc.agreed (proj (entries inc.log)) x = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hack)]
    cases hb : newRenoRecoveryEnd inc.agreed (entries inc.log) with
    | none =>
      have := holdNone hb
      exact ⟨fun e he => (by cases he), fun _ => by omega⟩
    | some e0 =>
      dsimp only
      obtain ⟨hE, h1, h2⟩ := hold e0 hb
      by_cases hlt : lt32 e0 (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        refine ⟨fun e he => (by cases he), fun _ => ?_⟩
        rw [hE, hu'] at hlt
        by_contra hge
        exact lt32_ofNat_le hlt (by omega) (by omega)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
        refine ⟨fun e he => ?_, fun he => by cases he⟩
        cases he
        refine ⟨hE, ?_, (by
          have hrv := congrArg UScalar.val hr
          rcases h2 with h2 | ⟨h2a, h2b, h2c⟩
          · exact Or.inl (by omega)
          · refine Or.inr ⟨by omega, by omega, fun hf => ?_⟩
            rcases fastKeep h2a hf with h | h
            · exact h2c h
            · omega)⟩
        by_contra hgt
        apply hlt
        rw [hE, hu']
        exact lt32_ofNat (by omega) (by omega)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hack)]
    have hsame' : row'.send.una.val = row.send.una.val := by
      by_contra hne
      apply hack
      unfold acksNew
      rw [hu, hu']
      exact lt32_ofNat (by omega) (by omega)
    by_cases hcond : ((newRenoRecoveryEnd inc.agreed (entries inc.log)).isNone &&
        (lossEpisode inc.agreed (entries inc.log)).1.isNone &&
        isDuplicateAck inc.agreed (proj (entries inc.log)) x &&
        decide (dupAcks inc.agreed (entries inc.log) = 2)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hnone, hep⟩, hdup⟩, hdup2⟩ := hcond
      have hr' := enter hnone hep hdup hdup2
      rw [hr] at hr'
      refine ⟨fun e he => ?_, fun he => by cases he⟩
      cases he
      refine ⟨by rw [hnxt, hr'], by omega, by omega⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      refine ⟨fun e he => ?_, fun he => ?_⟩
      · obtain ⟨hE, h1, h2⟩ := hold e he
        exact ⟨hE, by omega, (by
        have hrv := congrArg UScalar.val hr
        rcases h2 with h2 | ⟨h2a, h2b, h2c⟩
        · exact Or.inl (by omega)
        · refine Or.inr ⟨by omega, by omega, fun hf => ?_⟩
          rcases fastKeep h2a hf with h | h
          · exact h2c h
          · omega)⟩
      · have := holdNone he
        omega

theorem limitedSent_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : limitedSent a (tr ++ [e]) = limitedSent a tr := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact limitedSent_snoc_quiet a tr e q
  · unfold limitedSent
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem dupAcks_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : dupAcks a (tr ++ [e]) = dupAcks a tr := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact dupAcks_snoc_quiet a tr e q
  · unfold dupAcks
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A reaction entry never ends a loss episode: a quiet entry keeps it, a
loss detection opens one or keeps the open one. -/
theorem lossEpisode_none_of_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) (h : (lossEpisode a (tr ++ [e])).1 = none) : (lossEpisode a tr).1 = none := by
  rcases r with q | ⟨t, y, rfl⟩
  · rwa [lossEpisode_snoc_quiet a tr e q] at h
  · unfold lossEpisode at h ⊢
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    dsimp only at h
    split at h
    · rename_i ep hep
      rw [hep] at h
      cases h
    · cases h

theorem lossEpisode_none_of_append_reaction (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) (h : (lossEpisode a (tr ++ es)).1 = none) :
    (lossEpisode a tr).1 = none := by
  induction es generalizing tr with
  | nil => simpa using h
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp] at h
    exact lossEpisode_none_of_snoc_reaction a tr e (q e List.mem_cons_self)
      (ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx)) h)

/-- An old acknowledgment neither opens nor ends a loss episode. -/
theorem lossEpisode_fst_snoc_received_old (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore) (old : acksNew a (proj tr) x = false) :
    (lossEpisode a (tr ++ [.received x m])).1 = (lossEpisode a tr).1 := by
  unfold lossEpisode
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  split
  · rename_i ep hep
    rw [old, Bool.and_false]
    simp
  · rename_i hep
    split <;> (try split) <;> simp_all

/-- **Limited Transmit octets across an arrival.** An advancing ACK resets the
spec's count. Otherwise the native count is kept, or the arrival is a third
or later duplicate, or it opened a loss episode (`clear_limited_transmit` at
the third duplicate and at the SACK entry). An arrival that establishes the
connection has no Limited Transmit octets before it. -/
theorem limited_sync_received {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (est : established inc'.agreed inc'.proto = true →
      established inc.agreed inc.proto = true ∨ limitedSent inc.agreed (entries inc.log) = 0)
    (limited : row.send_cold.limited_sent.val ≤ row'.send_cold.limited_sent.val ∨
      3 ≤ dupAcks inc'.agreed (entries inc'.log) ∨
      (lossEpisode inc'.agreed (entries inc'.log)).1.isSome = true)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    HasFourTuple row'.state → established inc'.agreed inc'.proto = true →
      (lossEpisode inc'.agreed (entries inc'.log)).1 = none →
      dupAcks inc'.agreed (entries inc'.log) < 3 →
      limitedSent inc'.agreed (entries inc'.log) ≤ row'.send_cold.limited_sent.val := by
  intro hf hest hep hdup
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  have hls : limitedSent inc'.agreed (entries inc'.log) =
      limitedSent inc.agreed (entries inc.log ++ [.received x m]) := by
    rw [agreed, hlog, append_reaction_of_snoc _ (limitedSent_snoc_reaction inc.agreed) _ _ react]
  rw [hls]
  cases hack : acksNew inc.agreed (proj (entries inc.log)) x with
  | true =>
    unfold limitedSent
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [hack]
  | false =>
    rw [limitedSent_snoc_received_old _ _ x m hack]
    have hdupPre : dupAcks inc.agreed (entries inc.log) < 3 := by
      have hd := hdup
      rw [agreed, hlog, append_reaction_of_snoc _ (dupAcks_snoc_reaction inc.agreed) _ _ react,
        dupAcks_snoc_received, hack] at hd
      simp only [Bool.false_eq_true, ite_false] at hd
      split at hd <;> omega
    have hepPre : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
      have he := hep
      rw [agreed, hlog] at he
      have := lossEpisode_none_of_append_reaction inc.agreed _ es react he
      rwa [lossEpisode_fst_snoc_received_old _ _ x m hack] at this
    rcases est hest with hestPre | hzero
    · rcases limited with hl | hl | hl
      · exact Nat.le_trans (h.limited_sync (four' hf) hestPre hepPre hdupPre) hl
      · omega
      · rw [hep] at hl; cases hl
    · rw [hzero]; exact Nat.zero_le _

private theorem una_of_earliest {a : Agreed} {p : List Event} {y : UInt32}
    (h : earliestOutstanding a p = some y) : (sndState a p).una = y := by
  unfold earliestOutstanding at h
  dsimp only at h
  split at h
  · exact Option.some.inj h
  · cases h

theorem earliestRtoPosition_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : earliestRtoPosition a (tr ++ [e]) = earliestRtoPosition a tr := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact earliestRtoPosition_snoc_quiet a tr e q
  · have hp : proj (tr ++ [.lossDetected t y]) = proj tr := proj_snoc_none tr _ rfl
    have hd : deferredRtoOrigin a (tr ++ [.lossDetected t y]) = deferredRtoOrigin a tr := by
      unfold deferredRtoOrigin
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [earliestRtoPosition, hp, hd]

theorem ordinaryRtoStallSince_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) (y : UInt32) (hpos : earliestRtoPosition a tr = some y) :
    ordinaryRtoStallSince a (tr ++ [e]) y = ordinaryRtoStallSince a tr y := by
  rcases r with q | ⟨t, z, rfl⟩
  · exact ordinaryRtoStallSince_snoc_quiet a tr e q y hpos
  · have hp : proj (tr ++ [.lossDetected t z]) = proj tr := proj_snoc_none tr _ rfl
    have hd : deferredRtoOrigin a (tr ++ [.lossDetected t z]) = deferredRtoOrigin a tr := by
      unfold deferredRtoOrigin
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases rto_position_cases a tr y hpos with hout | ⟨o, ho, hseq⟩
    · unfold ordinaryRtoStallSince
      rw [hd]
      unfold stalledSince
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [hp, hout, ite_true]
    · exact ordinary_of_origin a tr _ y o ho hseq hd

theorem retransmissionTimeouts_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) (y : UInt32) (hpos : earliestRtoPosition a tr = some y) :
    retransmissionTimeouts a (tr ++ [e]) y = retransmissionTimeouts a tr y := by
  have ht : ∀ t, e ≠ .timerExpired t := by
    rcases r with q | ⟨t, z, rfl⟩
    · exact q.2.1
    · intro t' h; cases h
  have hr : ∀ x m, e ≠ .received x m := by
    rcases r with q | ⟨t, z, rfl⟩
    · exact not_received q
    · intro x m h; cases h
  rw [retransmissionTimeouts_snoc_other a tr y e ht hr, earliestRtoPosition_snoc_reaction a tr e r, hpos]
  simp

theorem rto_append_reaction (a : Agreed) (tr es : List (Entry Msg)) (q : ∀ e ∈ es, Reaction e)
    (y : UInt32) (hpos : earliestRtoPosition a tr = some y) :
    earliestRtoPosition a (tr ++ es) = some y ∧
    ordinaryRtoStallSince a (tr ++ es) y = ordinaryRtoStallSince a tr y ∧
    retransmissionTimeouts a (tr ++ es) y = retransmissionTimeouts a tr y := by
  induction es generalizing tr with
  | nil => simp [hpos]
  | cons e es ih =>
    have qe := q e List.mem_cons_self
    have hpos' : earliestRtoPosition a (tr ++ [e]) = some y := by
      rw [earliestRtoPosition_snoc_reaction a tr e qe, hpos]
    obtain ⟨h1, h2, h3⟩ := ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx)) hpos'
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    refine ⟨h1, ?_, ?_⟩
    · rw [h2, ordinaryRtoStallSince_snoc_reaction a tr e qe y hpos]
    · rw [h3, retransmissionTimeouts_snoc_reaction a tr e qe y hpos]

/-- **The retransmission origin after an advancing ACK.** An ACK that moves
the oldest outstanding octet starts a new stall at its arrival time with no
expiries counted; the native ACK processing sets `retry_since` to the arrival
clock and the count to zero (`arrive.rs`, the advance with data still
outstanding). -/
theorem retrans_origin_sync_advance {Bf Rn : Type} {row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {y : UInt32}
    (before : earliestOutstanding inc.agreed (proj (entries inc.log)) = some y)
    (after : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.received x]) =
      some (UInt32.ofNat row'.send.una.val))
    (moved : UInt32.ofNat row'.send.una.val ≠ y)
    (since : row'.retrans.retry_since.val = x.t) (count : row'.retrans.retransmissions.val = 0)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat row'.send.una.val) ∧
    ordinaryRtoStallSince inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val) =
      some row'.retrans.retry_since.val ∧
    row'.retrans.retransmissions.val =
      min (retransmissionTimeouts inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val))
        U8.max := by
  have hlog : entries inc'.log = ((entries inc.log) ++ [.received x m]) ++ es := by
    rw [log]; simp
  have hp := proj_snoc_received (entries inc.log) x m
  have horigin : deferredRtoOrigin inc.agreed ((entries inc.log) ++ [.received x m]) = none := by
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hp, before, after]
    simp [moved]
  have hpos1 : earliestRtoPosition inc.agreed ((entries inc.log) ++ [.received x m]) = some (UInt32.ofNat row'.send.una.val) := by
    simp only [earliestRtoPosition, hp, after, Option.some_or]
  have hstall : stalledSince inc.agreed ((entries inc.log) ++ [.received x m]) (UInt32.ofNat row'.send.una.val) = some x.t := by
    unfold stalledSince
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hp, TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding after,
      una_of_earliest before, una_of_earliest after]
    simp [Ne.symm moved]
  have hzero : retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row'.send.una.val) = 0 := by
    apply retransmissionTimeouts_of_no_position
    rw [show earliestRtoPosition inc.agreed (entries inc.log) = some y by
      simp only [earliestRtoPosition, before, Option.some_or]]
    intro h
    exact moved (Option.some.inj h).symm
  have hcount1 : retransmissionTimeouts inc.agreed ((entries inc.log) ++ [.received x m]) (UInt32.ofNat row'.send.una.val) = 0 := by
    rw [retransmissionTimeouts_snoc_received, hpos1, hzero]
    simp
  obtain ⟨p1, p2, p3⟩ := rto_append_reaction inc.agreed _ es react (UInt32.ofNat row'.send.una.val) hpos1
  rw [agreed, hlog, p1, p2, p3, hcount1, since, count]
  refine ⟨rfl, ?_, by simp⟩
  unfold ordinaryRtoStallSince
  simp [horigin, hstall]

/-! ## A sent segment -/

private theorem ordinary_eq (a : Agreed) (tr : List (Entry Msg)) (y : UInt32) :
    ordinaryRtoStallSince a tr y =
      (((deferredRtoOrigin a tr).filter (fun origin => origin.seq == y)).map (·.time)).or
        (stalledSince a tr y) := rfl

private theorem or_keep {D A A' : Option Nat} {s : Nat} (h : D.or A = some s)
    (k : A = some s → A' = some s) : D.or A' = some s := by
  cases D <;> simp_all

/-- A send never ends a running physical stall. -/
theorem stalledSince_sent_keep (a : Agreed) (tr : List (Entry Msg)) (x : Tx) (m : SendMore)
    (y : UInt32) {s : Nat} (h : stalledSince a tr y = some s) :
    stalledSince a (tr ++ [.sent x m]) y = some s := by
  unfold stalledSince at h ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, h]
  dsimp only
  split <;> rfl

theorem proj_snoc_sent (tr : List (Entry Msg)) (x : Tx) (m : SendMore) :
    proj (tr ++ [.sent x m]) = proj tr ++ [.sent x] := by
  unfold proj
  rw [List.filterMap_append]
  simp [Entry.event?]

theorem newRenoRecoveryEnd_snoc_sent (a : Agreed) (tr : List (Entry Msg)) (x : Tx)
    (m : SendMore) :
    newRenoRecoveryEnd a (tr ++ [.sent x m]) =
      if (sndState a (proj tr)).iss.isNone && x.seg.isSyn then some (x.seg.header.seq + 1)
      else newRenoRecoveryEnd a tr := by
  unfold newRenoRecoveryEnd
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem timeouts_before_snoc (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (y : UInt32) (notTimer : ∀ t, e ≠ .timerExpired t)
    (count : 0 < retransmissionTimeouts a (tr ++ [e]) y) :
    0 < retransmissionTimeouts a tr y := by
  cases e with
  | timerExpired t => exact (notTimer t rfl).elim
  | received x m =>
    rw [retransmissionTimeouts_snoc_received] at count
    split at count
    · omega
    · split at count <;> omega
  | _ =>
    all_goals
      rw [retransmissionTimeouts_snoc_other] at count
      · split at count <;> omega
      · exact notTimer
      · intro _ _ impossible; cases impossible

/-- A nonzero timeout count still has the recovery end set by the timer. -/
theorem newRenoRecoveryEnd_of_timeouts (a : Agreed) (tr : List (Entry Msg)) (y : UInt32)
    (count : 0 < retransmissionTimeouts a tr y) : newRenoRecoveryEnd a tr ≠ none := by
  induction tr using List.reverseRecOn with
  | nil => exact (Nat.lt_irrefl 0 count).elim
  | append_singleton pre e ih =>
    cases e with
    | timerExpired t =>
      have active : earliestRtoPosition a pre = some y := by
        by_contra no
        simp [retransmissionTimeouts_snoc_timeout, no] at count
      rw [newRenoRecoveryEnd_snoc_timer]
      unfold earliestRtoPosition at active
      cases out : earliestOutstanding a (proj pre) with
      | some first => simp
      | none =>
        cases origin : deferredRtoOrigin a pre with
        | some held => simp
        | none => simp [out, origin] at active
    | received x m =>
      have noAdvance : acksNew a (proj pre) x = false := by
        cases hx : acksNew a (proj pre) x
        · rfl
        · rw [timeouts_snoc_advancing_ack _ _ _ _ _ hx] at count
          omega
      have old := timeouts_before_snoc a pre (.received x m) y (fun _ => nofun) count
      simp [newRenoRecoveryEnd_snoc_received, noAdvance, ih old]
    | sent x m =>
      have old := timeouts_before_snoc a pre (.sent x m) y (fun _ => nofun) count
      rw [newRenoRecoveryEnd_snoc_sent]
      split
      · simp
      · exact ih old
    | _ =>
      all_goals
        have old : 0 < retransmissionTimeouts a pre y := by
          apply timeouts_before_snoc _ _ _ _ _ count
          intro _ impossible
          cases impossible
        unfold newRenoRecoveryEnd
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        first
        | exact ih old
        | dsimp only; split <;> first | exact ih old | simp

private theorem timeouts_before_received_trigger (a : Agreed) (tr : List (Entry Msg)) (y : UInt32)
    {j : Nat} {x : Rx} {m : RecvMore}
    (trigger : lastTrigger tr = some (j, .received x m))
    (count : 0 < retransmissionTimeouts a tr y) :
    0 < retransmissionTimeouts a (tr.take j) y := by
  induction tr using List.reverseRecOn with
  | nil => exact (Nat.lt_irrefl 0 count).elim
  | append_singleton pre last ih =>
    cases reaction : last.isReaction with
    | true =>
      have before : lastTrigger pre = some (j, .received x m) := by
        rwa [lastTrigger_snoc_reaction _ _ reaction] at trigger
      have inside := (List.getElem?_eq_some_iff.mp (lastTrigger_getElem? before)).1
      rw [List.take_append_of_le_length (Nat.le_of_lt inside)]
      apply ih before (timeouts_before_snoc _ _ _ _ ?_ count)
      intro _ equal
      subst last
      cases reaction
    | false =>
      have atLast : lastTrigger (pre ++ [last]) = some (pre.length, last) := by
        simpa using lastTrigger_of_getLast (List.getLast?_concat (l := pre) (a := last)) reaction
      rw [atLast] at trigger
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj trigger)
      rw [List.take_left' rfl]
      exact timeouts_before_snoc a pre (.received x m) y (fun _ => nofun) count

/-- Fast retransmit without SACK requires the recovery end of an earlier timeout to have cleared. -/
theorem fastRetransmitLoss_false_of_timeouts (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (lost oldest : UInt32) (count : 0 < retransmissionTimeouts a tr oldest) :
    fastRetransmitLoss a tr t lost = false := by
  cases loss : fastRetransmitLoss a tr t lost
  · rfl
  · unfold fastRetransmitLoss at loss
    split at loss
    · rename_i j x m trigger
      have prior := timeouts_before_received_trigger a tr oldest trigger count
      have endSet := newRenoRecoveryEnd_of_timeouts a _ oldest prior
      simp [entersFastRecovery, endSet] at loss
    · cases loss

/-- An active loss episode without SACK has no timeout count at the current stall. -/
theorem timeouts_of_partial_episode (a : Agreed) (tr : List (Entry Msg)) (y : UInt32)
    (lossOk : LossDetectedOk a tr) (noSack : sackAgreed (proj tr) = false)
    (episode : (lossEpisode a tr).1.isSome = true) :
    retransmissionTimeouts a tr y = 0 := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre e ih =>
    by_contra nonzero
    have count := Nat.pos_of_ne_zero nonzero
    have earlierOk : LossDetectedOk a pre := fun pe member =>
      lossOk pe (by rw [TcpLayerUser.prefixes_snoc]; exact List.mem_append_left _ member)
    have earlierNoSack : sackAgreed (proj pre) = false := by
      cases sack : sackAgreed (proj pre)
      · rfl
      · rw [TcpProtoSpec.SendStream.proj_append,
          TcpLayerTopRowSackMerge.sackAgreed_append sack] at noSack
        cases noSack
    have older (prior : (lossEpisode a pre).1.isSome = true) (noTimer : ∀ t, e ≠ .timerExpired t) :
        False := by
      have before := timeouts_before_snoc a pre e y noTimer count
      rw [ih earlierOk earlierNoSack prior] at before
      exact Nat.lt_irrefl 0 before
    cases e with
    | timerExpired t =>
      rw [lossEpisode_fst_snoc_timer] at episode
      cases episode
    | lossDetected t lost =>
      cases prior : (lossEpisode a pre).1 with
      | some ep => exact older (by rw [prior]; rfl) (fun _ => nofun)
      | none =>
        have permitted := lossOk (pre, .lossDetected t lost)
          (by rw [TcpLayerUser.prefixes_snoc]; simp)
        obtain ⟨-, evidence, -⟩ := permitted
        rcases evidence with ⟨sack, -⟩ | ⟨-, fast⟩ | ⟨already, -⟩
        · rw [earlierNoSack] at sack
          cases sack
        · have before := timeouts_before_snoc a pre (.lossDetected t lost) y (fun _ => nofun) count
          rw [fastRetransmitLoss_false_of_timeouts a pre t lost y before] at fast
          cases fast
        · rw [prior] at already
          cases already
    | sent x m =>
      apply older ?_ (fun _ => nofun)
      rwa [TcpLayerTopRoundSpec.lossEpisode_snoc_sent_fst] at episode
    | received x m =>
      apply older ?_ (fun _ => nofun)
      have noAdvance : acksNew a (proj pre) x = false := by
        cases moved : acksNew a (proj pre) x
        · rfl
        · rw [timeouts_snoc_advancing_ack _ _ _ _ _ moved] at count
          omega
      rwa [lossEpisode_fst_snoc_received_old _ _ _ _ noAdvance] at episode
    | _ =>
      all_goals
        apply older ?_ (by intro _ impossible; cases impossible)
        unfold lossEpisode at episode
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at episode
        exact episode

/-- **NewReno's recovery end across a send.** Our first SYN starts the end at
ISS + 1 (RFC 6582 section 3.2: `recover` is initialized to ISS), which the
native row has as `recover = ISS` with SND.UNA = ISS and SND.MAX = ISS + 1
(`firstSyn`); any other send keeps the end, and the native send keeps ISS,
SND.UNA and `recover` and does not lower SND.MAX. A send before our SYN is
sent is the first SYN (`pre`). The ISS, and with it SND.UNA, SND.MAX and
`recover`, may be seated in the step that sends the first SYN, so the
native send keeps them only once our SYN is out (`una`, `smax`, `recover`). -/
theorem newreno_sync_sent {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Tx} {m : SendMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row.send.iss.val < row.send.max.val → row'.send.una = row.send.una)
    (smax : row.send.iss.val < row.send.max.val → row.send.max.val ≤ row'.send.max.val)
    (recover : row.send.iss.val < row.send.max.val →
      row'.congestion.recover = row.congestion.recover)
    (pre : row.send.iss.val < row.send.max.val ∨
      ((sndState inc.agreed (proj (entries inc.log))).iss = none ∧ x.seg.isSyn = true))
    (firstSyn : (sndState inc.agreed (proj (entries inc.log))).iss = none → x.seg.isSyn = true →
      x.seg.header.seq + 1 = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val)
    (fastKeep : row'.congestion.recovery = .Fast → row.congestion.recovery = .Fast)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .sent x m :: es)
    (quiet : ∀ e ∈ es, Quiet e) :
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        (row'.congestion.recover.val + 1 ≤ row'.send.max.val ∨
          (row'.send.una.val = row'.send.max.val ∧ row'.congestion.recover.val = row'.send.una.val ∧
            row'.congestion.recovery ≠ .Fast))) ∧
      (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val) := by
  intro hf _
  have hlog : entries inc'.log = (entries inc.log ++ [.sent x m]) ++ es := by
    rw [log]; simp
  rw [agreed, hlog, append_quiet_of_snoc _ (newRenoRecoveryEnd_snoc_quiet inc.agreed) _ _ quiet,
    newRenoRecoveryEnd_snoc_sent]
  by_cases hcond : ((sndState inc.agreed (proj (entries inc.log))).iss.isNone && x.seg.isSyn) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
    obtain ⟨h1, h2, h3⟩ := firstSyn hcond.1 hcond.2
    refine ⟨fun e he => ?_, fun he => by cases he⟩
    cases he
    exact ⟨h1, h2, Or.inl h3⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    have hsyn : row.send.iss.val < row.send.max.val := by
      rcases pre with hp | ⟨hp1, hp2⟩
      · exact hp
      · exact absurd (by simp [hp1, hp2]) hcond
    obtain ⟨hold, holdNone⟩ := h.newreno_sync (four' hf) hsyn
    have hmax := smax hsyn
    rw [una hsyn, recover hsyn]
    refine ⟨fun e he => ?_, fun he => holdNone he⟩
    obtain ⟨hE, h1, h2⟩ := hold e he
    refine ⟨hE, h1, ?_⟩
    rcases h2 with h2 | ⟨h2a, h2b, h2c⟩
    · exact Or.inl (by omega)
    · by_cases hm : row.send.max.val < row'.send.max.val
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega, fun hf => h2c (fastKeep hf)⟩

/-- **The retransmission origin across a send with data outstanding.** A
send (new data or a retransmission) while SND.UNA is outstanding keeps the
oldest position, its ordinary origin and its count; the native send keeps
`retry_since` and the count when the retransmission timer is running. -/
theorem retrans_origin_sync_sent_flight {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Tx} {m : SendMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (flight : row.send.una.val < row.send.max.val)
    (after : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.sent x]) =
      some (UInt32.ofNat row.send.una.val))
    (una : row'.send.una = row.send.una)
    (since : row'.retrans.retry_since = row.retrans.retry_since)
    (count : row'.retrans.retransmissions = row.retrans.retransmissions)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .sent x m :: es)
    (quiet : ∀ e ∈ es, Quiet e) :
    HasFourTuple row'.state →
    earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat row'.send.una.val) ∧
    ordinaryRtoStallSince inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val) =
      some row'.retrans.retry_since.val ∧
    row'.retrans.retransmissions.val =
      min (retransmissionTimeouts inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val))
        U8.max := by
  intro hf
  obtain ⟨hpos, hsince, hcount⟩ := h.retrans_origin_sync (four' hf) flight
  have hlog : entries inc'.log = (entries inc.log ++ [.sent x m]) ++ es := by
    rw [log]; simp
  have hp := proj_snoc_sent (entries inc.log) x m
  have hpos1 : earliestRtoPosition inc.agreed (entries inc.log ++ [.sent x m]) =
      some (UInt32.ofNat row.send.una.val) := by
    simp only [earliestRtoPosition, hp, after, Option.some_or]
  have hord : ordinaryRtoStallSince inc.agreed (entries inc.log ++ [.sent x m])
      (UInt32.ofNat row.send.una.val) = some row.retrans.retry_since.val := by
    rcases rto_position_cases inc.agreed (entries inc.log) _ hpos with _ | ⟨o, ho, hseq⟩
    · rw [ordinary_eq] at hsince ⊢
      rw [deferredRtoOrigin_snoc_sent]
      exact or_keep hsince (stalledSince_sent_keep _ _ x m _)
    · rw [ordinary_of_origin inc.agreed _ _ _ o ho hseq (deferredRtoOrigin_snoc_sent _ _ x m)]
      exact hsince
  have hcnt : retransmissionTimeouts inc.agreed (entries inc.log ++ [.sent x m])
      (UInt32.ofNat row.send.una.val) =
      retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
    rw [retransmissionTimeouts_snoc_other _ _ _ (.sent x m) (by intro t hh; cases hh)
      (by intro r n hh; cases hh), hpos1]
    simp
  obtain ⟨p1, p2, p3⟩ := rto_append_quiet inc.agreed _ es quiet _ hpos1
  rw [agreed, hlog, una, since, count, p1, p2, p3, hord, hcnt]
  exact ⟨rfl, rfl, hcount⟩

/-- **The retransmission origin across an arrival that keeps SND.UNA.** With
data outstanding and the oldest octet unchanged, a processed ACK in the
zero-window regime restarts the stall at the arrival with no expiries
counted (`zw`); any other arrival keeps the origin and the count, as the
native row keeps `retry_since` and the count (`same`). -/
theorem retrans_origin_sync_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (flight : row.send.una.val < row.send.max.val)
    (before : earliestOutstanding inc.agreed (proj (entries inc.log)) =
      some (UInt32.ofNat row.send.una.val))
    (after : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.received x]) =
      some (UInt32.ofNat row.send.una.val))
    (una : row'.send.una = row.send.una)
    (zw : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = true →
      row'.retrans.retry_since.val = x.t ∧ row'.retrans.retransmissions.val = 0)
    (same : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = false →
      row'.retrans.retry_since = row.retrans.retry_since ∧
        row'.retrans.retransmissions = row.retrans.retransmissions)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    HasFourTuple row'.state →
    earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat row'.send.una.val) ∧
    ordinaryRtoStallSince inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val) =
      some row'.retrans.retry_since.val ∧
    row'.retrans.retransmissions.val =
      min (retransmissionTimeouts inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val))
        U8.max := by
  intro hf
  obtain ⟨hpos, hsince, hcount⟩ := h.retrans_origin_sync (four' hf) flight
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  have hp := proj_snoc_received (entries inc.log) x m
  have hpos1 : earliestRtoPosition inc.agreed (entries inc.log ++ [.received x m]) =
      some (UInt32.ofNat row.send.una.val) := by
    simp only [earliestRtoPosition, hp, after, Option.some_or]
  have hcnt1 := retransmissionTimeouts_snoc_received inc.agreed (entries inc.log)
    (UInt32.ofNat row.send.una.val) x m
  rw [hpos1, hp] at hcnt1
  obtain ⟨p1, p2, p3⟩ := rto_append_reaction inc.agreed _ es react _ hpos1
  rw [agreed, hlog, una, p1, p2, p3]
  refine ⟨rfl, ?_, ?_⟩
  · rw [ordinary_eq]
    have hout' := TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding after
    cases hz : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x])))
    · -- the origin and the physical stall are both kept
      obtain ⟨hs, _⟩ := same hz
      rw [hs]
      rw [ordinary_eq] at hsince
      have hd : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) =
          deferredRtoOrigin inc.agreed (entries inc.log) := by
        unfold deferredRtoOrigin
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only
        rw [hp, before, after]
        simp only [Option.isSome_some, bne_self_eq_false, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte]
        rw [show (x.seg.header.flags.ack && x.d.action == .process &&
          (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
            zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = false from hz]
        rfl
      rw [hd]
      refine or_keep hsince (fun hst => ?_)
      unfold stalledSince at hst ⊢
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hst]
      dsimp only
      rw [hp, hout', una_of_earliest before, una_of_earliest after]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_or]
      rw [show (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = false from hz]
      rfl
    · -- a zero-window ACK restarts the stall
      obtain ⟨hs, _⟩ := zw hz
      rw [hs]
      have hd : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) = none := by
        unfold deferredRtoOrigin
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only
        rw [hp, before, after]
        simp only [Option.isSome_some, bne_self_eq_false, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte]
        rw [show (x.seg.header.flags.ack && x.d.action == .process &&
          (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
            zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = true from hz]
        rfl
      rw [hd]
      unfold stalledSince
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [hp, hout']
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.filter_none,
        Option.none_or]
      rw [show (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = true from hz]
      simp
  · cases hz : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x])))
    · obtain ⟨_, hc⟩ := same hz
      rw [hc, hcnt1]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [show (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = false from hz]
      exact hcount
    · obtain ⟨_, hc⟩ := zw hz
      rw [hc, hcnt1]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [show (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = true from hz]
      simp

/-! ## The post-RTO RecoveryPoint across an arrival and a send -/

theorem rtoRecoveryPoint_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : rtoRecoveryPoint a (tr ++ [e]) = rtoRecoveryPoint a tr := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact rtoRecoveryPoint_snoc_quiet a tr e q
  · unfold rtoRecoveryPoint
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem rtoRecoveryPoint_snoc_received (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore) :
    rtoRecoveryPoint a (tr ++ [.received x m]) =
      match rtoRecoveryPoint a tr with
      | none => none
      | some rp =>
        if acksNew a (proj tr) x && le32 rp (sndState a (proj (tr ++ [.received x m]))).una
        then none
        else rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- **The post-RTO RecoveryPoint across an arrival.** The point clears once
SND.UNA reaches it; while it stands native `recover` is kept (`recover`:
neither fast retransmit nor a SACK entry can start below it). -/
theorem rto_sync_received {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una =
      UInt32.ofNat row'.send.una.val)
    (mono : row.send.una.val ≤ row'.send.una.val) (una_le : row'.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (iss : row'.send.iss = row.send.iss) (smax : row'.send.max = row.send.max)
    (recover : rtoRecoveryPoint inc.agreed (entries inc.log) ≠ none →
      row'.congestion.recover = row.congestion.recover)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      ∀ rp, rtoRecoveryPoint inc'.agreed (entries inc'.log) = some rp →
        rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val := by
  intro hf hsyn rp hrp
  rw [iss, smax] at hsyn
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  rw [agreed, hlog, append_reaction_of_snoc _ (rtoRecoveryPoint_snoc_reaction inc.agreed) _ _ react,
    rtoRecoveryPoint_snoc_received, proj_snoc_received] at hrp
  cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
  | none => rw [hr0] at hrp; cases hrp
  | some r0 =>
    rw [hr0] at hrp
    dsimp only at hrp
    obtain ⟨hE, h1, h2⟩ := h.rto_sync (four' hf) hsyn r0 hr0
    have hrec := recover (by rw [hr0]; exact Option.some_ne_none r0)
    by_cases hc : (acksNew inc.agreed (proj (entries inc.log)) x &&
        le32 r0 (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hrp; cases hrp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hrp
      cases hrp
      rw [hrec, smax]
      refine ⟨hE, ?_, h2⟩
      by_contra hgt
      apply hc
      have hack : acksNew inc.agreed (proj (entries inc.log)) x = true := by
        unfold acksNew
        rw [hu, hu']
        exact lt32_ofNat (by omega) (by omega)
      rw [hack, hE, hu', Bool.true_and]
      unfold le32
      by_cases heq : row.congestion.recover.val + 1 = row'.send.una.val
      · rw [heq]; simp
      · rw [lt32_ofNat (by omega) (by omega), Bool.or_true]

/-- **The post-RTO RecoveryPoint across a send.** A send changes neither the
point nor SND.UNA nor `recover`, and does not lower SND.MAX. A send before
our SYN is sent has no point yet (`pre`). -/
theorem rto_sync_sent {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Tx} {m : SendMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row'.send.una = row.send.una) (smax : row.send.max.val ≤ row'.send.max.val)
    (recover : row'.congestion.recover = row.congestion.recover)
    (pre : row.send.iss.val < row.send.max.val ∨
      rtoRecoveryPoint inc.agreed (entries inc.log) = none)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .sent x m :: es)
    (quiet : ∀ e ∈ es, Quiet e) :
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      ∀ rp, rtoRecoveryPoint inc'.agreed (entries inc'.log) = some rp →
        rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val := by
  intro hf _ rp hrp
  have hlog : entries inc'.log = (entries inc.log ++ [.sent x m]) ++ es := by
    rw [log]; simp
  have hsent : rtoRecoveryPoint inc.agreed (entries inc.log ++ [.sent x m]) =
      rtoRecoveryPoint inc.agreed (entries inc.log) := by
    unfold rtoRecoveryPoint
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [agreed, hlog, append_quiet_of_snoc _ (rtoRecoveryPoint_snoc_quiet inc.agreed) _ _ quiet,
    hsent] at hrp
  rcases pre with hsyn | hnone
  · obtain ⟨hE, h1, h2⟩ := h.rto_sync (four' hf) hsyn rp hrp
    rw [una, recover]
    exact ⟨hE, h1, by omega⟩
  · rw [hnone] at hrp; cases hrp

/-! ## A first segment handed to the layer below -/

private theorem fold_snoc_deferred {β : Type} (step : β → List (Entry Msg) × Entry Msg → β)
    (init : β) (tr : List (Entry Msg)) (t : Nat) (y : UInt32) (syn : Bool) :
    (prefixes (tr ++ [.lowerDeferred t y syn])).foldl step init =
      step ((prefixes tr).foldl step init) (tr, .lowerDeferred t y syn) := by
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **Arming the retry timer for a first segment held below TCP**
(`arm_deferred_first`). Nothing is outstanding, no hand-off was pending and
there is no deferred origin; the log gains `.lowerDeferred t SND.UNA syn`
and the native row marks the hand-off `Deferred`, starts `retry_since` at `t`
and zeroes the count, keeping the other read fields. -/
theorem RowRecovery.lowerDeferred {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {syn : Bool} (h : RowRecovery row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (flight : earliestOutstanding inc.agreed inc.proto = none)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (idle : row.send.una = row.send.max)
    (recover : row'.congestion.recover = row.congestion.recover)
    (limited : row'.send_cold.limited_sent = row.send_cold.limited_sent)
    (since : row'.retrans.retry_since.val = t)
    (count : row'.retrans.retransmissions.val = 0)
    (handoff : row'.retrans.first_handoff = .Deferred)
    (fresh : row.retrans.first_handoff = .None)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.lowerDeferred t (UInt32.ofNat row.send.una.val) syn])
    (synSent : row'.state = .SynSent → row.state = .SynSent)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (karnUnsampled : KarnUnsampled row inc → KarnUnsampled row' inc')
    (rtoEst : RtoEst row inc → RtoEst row' inc')
    (lastSend : LastSendLe row inc → LastSendLe row' inc')
    (origin : DeferredOriginRowInv row inc → DeferredOriginRowInv row' inc')
    (sinceFar : UnaSinceFar row → UnaSinceFar row')
    (resentEnd : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (fastGate : FastGate row inc → FastGate row' inc')
    (next : row'.send.next = row.send.next) (r1 : R1Row row' inc')
    (resend : row'.incarnation.resend = row.incarnation.resend := by rr_keep)
    (roundCold : RoundColdKept row row' := by
      exact ⟨by rr_keep, by rr_keep, by rr_keep, by rr_keep, by rr_keep⟩)
    (repair : row'.congestion.repair = row.congestion.repair := by rr_keep)
    (iwRow : TcpLayerTopRowIwCount.IwCount row inc' → TcpLayerTopRowIwCount.IwCount row' inc' := by iw_row)
    (ltRow : TcpLayerTopRowIwCount.LtCredit row inc' → TcpLayerTopRowIwCount.LtCredit row' inc' := by lt_row) :
    RowRecovery row' inc' := by
  have hp : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [log, proj_snoc_lowerDeferred]
  have hf : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := flight
  have hpositions : ∀ y, timerResentPosition inc'.agreed (entries inc'.log) y =
      timerResentPosition inc.agreed (entries inc.log) y := fun y => by
    rw [agreed, log]
    exact timerResentPosition_snoc_other _ _ _ _ (fun _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, karnUnsampled h.karn_unsampled, rtoEst h.rto_est_sync,
    lastSend h.last_send_sync, fun f => origin (h.deferred_origin (four f)),
    sinceFar h.una_since_far, flightCover_of_idle (by rw [una, smax, idle]),
    h.resent_sync.of_same four iss una smax resentEnd recovery hpositions (fun _ => by rw [hp, agreed]),
    DupIdle.of_same h.dup_idle four una smax (Or.inl (by
      rw [agreed, log, dupAcks_snoc_nonrx _ _ _ (fun _ _ h => by cases h) (fun _ h => by cases h)])), fastGate h.fast_gate,
    h.go_back.of_step_quiet (fun hf hlt _ => ⟨four hf, by rw [← next, ← smax]; exact hlt,
        Nat.le_of_eq (by rw [una]), Nat.le_of_eq (by rw [next])⟩) agreed _ log (by simp),
    h.go_back_pending.of_step (fun hf _ => ⟨four hf, Nat.le_of_eq (by rw [next]),
        Nat.le_of_eq (by rw [smax]), iss, Nat.le_of_eq (by rw [una])⟩) agreed _ log (by simp)
      (fun hs => by rw [hp]; exact hs),
    RxtHigh.of_idle (Nat.le_of_eq (by rw [una, smax, idle])),
    h.lost_owed.of_same four una smax resend recovery,
    specRound_lowerDeferred h.spec_round four recovery repair una roundCold resend agreed log, r1,
    iwRow (h.iw_count.of_log (iwLogKept_append_silent agreed log
      (by simp [Silent, Entry.event?]))),
    ltRow (h.lt_credit.of_log (ltLogKept_append_ltQuiet agreed log
      (by simp [LtQuiet, Silent, Entry.event?])))⟩
  · intro hf' hsyn
    have hn : newRenoRecoveryEnd inc'.agreed (entries inc'.log) =
        newRenoRecoveryEnd inc.agreed (entries inc.log) := by
      rw [agreed, log]; unfold newRenoRecoveryEnd; rw [fold_snoc_deferred]
    rw [hn, una, smax, recover, recovery]
    rw [iss, smax] at hsyn
    exact h.newreno_sync (four hf') hsyn
  · intro hf' hest hep hdup
    have hl : limitedSent inc'.agreed (entries inc'.log) =
        limitedSent inc.agreed (entries inc.log) := by
      rw [agreed, log]; unfold limitedSent; rw [fold_snoc_deferred]
    have he : lossEpisode inc'.agreed (entries inc'.log) = lossEpisode inc.agreed (entries inc.log) := by
      rw [agreed, log]; unfold lossEpisode; rw [fold_snoc_deferred]
    have hd : dupAcks inc'.agreed (entries inc'.log) = dupAcks inc.agreed (entries inc.log) := by
      rw [agreed, log]; unfold dupAcks; rw [fold_snoc_deferred]
    rw [hp, agreed] at hest
    rw [he] at hep
    rw [hd] at hdup
    rw [hl, limited]
    exact h.limited_sync (four hf') hest hep hdup
  · intro _ hflight
    rw [una, smax, idle] at hflight
    exact absurd hflight (Nat.lt_irrefl _)
  · intro hf' hsyn rp hrp
    have hr : rtoRecoveryPoint inc'.agreed (entries inc'.log) =
        rtoRecoveryPoint inc.agreed (entries inc.log) := by
      rw [agreed, log]; unfold rtoRecoveryPoint; rw [fold_snoc_deferred]
    rw [hr] at hrp
    rw [una, smax, recover]
    rw [iss, smax] at hsyn
    exact h.rto_sync (four hf') hsyn rp hrp
  · intro hf' _
    have hnone := (h.handoff_sync (four hf') idle).2 fresh
    rw [handoff, una, agreed, log]
    refine ⟨fun _ => ⟨_, deferredRtoOrigin_snoc_lowerDeferred inc.agreed _ t (UInt32.ofNat row.send.una.val) syn hf hnone,
      rfl, by rw [since], earliestRtoPosition_snoc_lowerDeferred inc.agreed _ t (UInt32.ofNat row.send.una.val) syn hf hnone, ?_⟩,
      fun held => by cases held⟩
    simp [count, retransmissionTimeouts_snoc_lowerDeferred inc.agreed _ t
      (UInt32.ofNat row.send.una.val) syn hf hnone]
  · intro hst hsyns
    rw [hp] at hsyns
    rw [recovery]
    exact h.syn_resent_timeout (synSent hst) hsyns

/-! ## `syn_resent_timeout` producers -/

/-- OPEN: a log with at most one initial SYN sent. -/
theorem synResentTimeout_of_once {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (once : ((ourSyns inc.proto).filter (·.isInitialSyn)).length ≤ 1) :
    row.state = .SynSent → 1 < ((ourSyns inc.proto).filter (·.isInitialSyn)).length →
      row.congestion.recovery = .Timeout := by
  intro _ more
  omega

/-- A SYN retransmission: the row is in timeout recovery (the backoff that
armed the resend set it, `congestion::timeout`). -/
theorem synResentTimeout_of_timeout {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (timeout : row.congestion.recovery = .Timeout) :
    row.state = .SynSent → 1 < ((ourSyns inc.proto).filter (·.isInitialSyn)).length →
      row.congestion.recovery = .Timeout :=
  fun _ _ => timeout

/-- A step that keeps the recovery state and the SYNs sent. -/
theorem synResentTimeout_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowRecovery row inc) (synSent : row'.state = .SynSent → row.state = .SynSent)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (syns : ourSyns inc'.proto = ourSyns inc.proto) :
    row'.state = .SynSent → 1 < ((ourSyns inc'.proto).filter (·.isInitialSyn)).length →
      row'.congestion.recovery = .Timeout := by
  intro hst more
  rw [syns] at more
  rw [recovery]
  exact h.syn_resent_timeout (synSent hst) more

#print axioms RowRecovery.newreno
#print axioms RowRecovery.retry
#print axioms RowRecovery.append_quiet
#print axioms RowRecovery.backoff
#print axioms RowRecovery.of_idle
#print axioms RowRecovery.of_presyn
#print axioms newreno_sync_received
#print axioms timeouts_of_partial_episode
#print axioms limited_sync_received
#print axioms retrans_origin_sync_advance
#print axioms newreno_sync_sent
#print axioms retrans_origin_sync_sent_flight
#print axioms retrans_origin_sync_same
#print axioms RowRecovery.rtoStrict
#print axioms RowRecovery.newrenoNone
#print axioms rto_sync_received
#print axioms rto_sync_sent
#print axioms RowRecovery.retryDeferred
#print axioms RowRecovery.lowerDeferred
#print axioms ourSyns_snoc_quiet
#print axioms synResentTimeout_of_once
#print axioms synResentTimeout_of_timeout
#print axioms synResentTimeout_of_same

/-! ## `karn_unsampled` and `rto_est_sync` producers -/






theorem rtoEst_of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RtoEst row inc := fun four => absurd four h

/-- The same estimator against a log whose RTO state is unchanged. -/
theorem rtoEst_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : RtoEst row inc) (four : HasFourTuple row'.state → HasFourTuple row.state)
    (rtt : row'.rtt = row.rtt)
    (rto : (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate =
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate) :
    RtoEst row' inc' := fun f => by
  rw [rtt, rto]
  exact old (four f)


/-- Appending entries that are no sends keeps which earlier sends were sent once
(`sentOnce_snoc_iff` for a list). -/
theorem sentOnce_append_iff {a : Agreed} {tr es : List (Entry Msg)}
    (hes : ∀ e ∈ es, ∀ z m, e ≠ .sent z m) {i : Nat} (hi : i < tr.length) {s : Tx} :
    sentOnce a (tr ++ es) i s ↔ sentOnce a tr i s := by
  constructor
  · intro h j hj hji z m hzj hss y hocc hout
    apply h j (by simp only [List.length_append]; omega) hji z m
      (by rwa [List.getElem?_append_left hj])
      (by rwa [List.take_append_of_le_length (Nat.le_of_lt hj)]) y hocc
    intro l hl1 hl2
    have hle : l ≤ tr.length := by omega
    rw [List.take_append_of_le_length hle]
    exact hout l hl1 hl2
  · intro h j hj hji z m hzj hss y hocc hout
    have hjlt : j < tr.length := lt_of_sent_append hes hzj
    rw [List.getElem?_append_left hjlt] at hzj
    rw [List.take_append_of_le_length (Nat.le_of_lt hjlt)] at hss
    apply h j hjlt hji z m hzj hss y hocc
    intro l hl1 hl2
    have hle : l ≤ tr.length := by omega
    have h0 := hout l hl1 hl2
    rwa [List.take_append_of_le_length hle] at h0

/-- Appending an entry that is no send keeps which earlier sends were sent once. -/
theorem sentOnce_snoc_iff {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    (he : ∀ z m, e ≠ .sent z m) {i : Nat} (hi : i < tr.length) {s : Tx} :
    sentOnce a (tr ++ [e]) i s ↔ sentOnce a tr i s :=
  sentOnce_append_iff (fun e' he' => by
    rw [List.mem_singleton] at he'
    rw [he']
    exact he) hi

/-- **The frame of Karn's clause.** A step that keeps an active marker, does not lower
SND.UNA, does not raise SND.MAX, keeps the timestamp option and appends entries that are no
sends: every send of the new log is one of the old log, with fewer settling entries after it
in the old log. -/
theorem karnUnsampled_frame {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (old : KarnUnsampled row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (stamps : row'.agreed.stamps = row.agreed.stamps)
    (karn : row.karn.active = true → row'.karn = row.karn)
    (una : row.send.una.val ≤ row'.send.una.val) (smax : row'.send.max.val ≤ row.send.max.val)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (hes : ∀ e ∈ es, ∀ z m, e ≠ .sent z m) : KarnUnsampled row' inc' := by
  intro f off i s n his hss hsoi hlen hne
  rw [stamps] at off
  rw [log] at his hss hsoi hne
  rw [agreed] at hss hsoi hne
  have hilt : i < (entries inc.log).length := lt_of_sent_append hes his
  rw [List.getElem?_append_left hilt] at his
  rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
  rw [sentOnce_append_iff hes hilt] at hsoi
  obtain ⟨act, hy⟩ := old (four f) off i s n his hss hsoi hlen (fun e => hne (e.append es))
  have hk := karn act
  refine ⟨by rw [hk]; exact act, fun y hy1 hy2 hyocc hlt => ?_⟩
  rw [hk] at hlt ⊢
  exact hy y (Nat.le_trans una hy1) (Nat.lt_of_lt_of_le hy2 smax) hyocc hlt

#print axioms karnUnsampled_frame

/-- A segment sent once in a log with entries appended was sent once before them. -/
theorem sentOnce_of_append {a : Agreed} {tr es : List (Entry Msg)}
    {i : Nat} (hi : i < tr.length) {s : Tx} (h : sentOnce a (tr ++ es) i s) :
    sentOnce a tr i s := by
  intro j hj hji z m hzj hss y hocc hout
  apply h j (by simp only [List.length_append]; omega) hji z m
    (by rwa [List.getElem?_append_left hj]) (by rwa [List.take_append_of_le_length (Nat.le_of_lt hj)])
    y hocc
  intro l hl1 hl2
  have hle : l ≤ tr.length := by omega
  rw [List.take_append_of_le_length hle]
  exact hout l hl1 hl2

/-- Karn's clause for explicit marker and send values (`KarnUnsampled` without the row):
the form a saved incarnation carries. -/
def KarnUnsampledAt (a : Agreed) (tr : List (Entry Msg)) (stamps : conn.Stamps) (active : Bool)
    (kseq una smax : Nat) : Prop :=
  stamps = .Off →
    ∀ i s n, tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true →
      sentOnce a tr i s →
      0 < s.seg.segLen →
      ¬ KarnEv a tr i →
      active = true ∧
      ∀ y : Nat, una ≤ y → y < smax →
        occupies s.seg (UInt32.ofNat y) = true → y < kseq →
        occupies s.seg (UInt32.ofNat (kseq - 1)) = true

theorem KarnUnsampled.at {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : KarnUnsampled row inc) (four : HasFourTuple row.state) :
    KarnUnsampledAt inc.agreed (entries inc.log) row.agreed.stamps row.karn.active
      row.karn.seq.val row.send.una.val row.send.max.val :=
  h four

/-- **The frame on explicit values.** Appending entries whose sends are resets keeps the
clause, with the marker kept while active, SND.UNA not lower and SND.MAX not higher. -/
theorem KarnUnsampledAt.append {a : Agreed} {tr es : List (Entry Msg)} {stamps : conn.Stamps}
    {active active' : Bool} {kseq kseq' una una' smax smax' : Nat}
    (old : KarnUnsampledAt a tr stamps active kseq una smax)
    (karn : active = true → active' = true ∧ kseq' = kseq)
    (hu : una ≤ una') (hm : smax' ≤ smax)
    (hes : ∀ e ∈ es, ∀ z m, e = .sent z m → z.seg.header.flags.rst = true) :
    KarnUnsampledAt a (tr ++ es) stamps active' kseq' una' smax' := by
  intro off i s n his hss hsoi hlen hne
  have hilt : i < tr.length := by
    by_contra hge
    rw [List.getElem?_append_right (by omega)] at his
    have hrst := hes _ (List.mem_of_getElem? his) s n rfl
    simp [streamSend, hrst] at hss
  rw [List.getElem?_append_left hilt] at his
  rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
  obtain ⟨act, hy⟩ := old off i s n his hss (sentOnce_of_append hilt hsoi) hlen
    (fun e => hne (e.append es))
  obtain ⟨act', hk⟩ := karn act
  refine ⟨act', fun y hy1 hy2 hyocc hlt => ?_⟩
  rw [hk] at hlt ⊢
  exact hy y (Nat.le_trans hu hy1) (Nat.lt_of_lt_of_le hy2 hm) hyocc hlt

theorem karnUnsampled_of_at {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : HasFourTuple row.state → KarnUnsampledAt inc.agreed (entries inc.log) row.agreed.stamps
      row.karn.active row.karn.seq.val row.send.una.val row.send.max.val) :
    KarnUnsampled row inc :=
  h

/-- The frame with a reset appended (`KarnUnsampledAt.append`). -/
theorem karnUnsampled_frame_rst {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (old : KarnUnsampled row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (stamps : row'.agreed.stamps = row.agreed.stamps)
    (karn : row.karn.active = true → row'.karn = row.karn)
    (una : row.send.una.val ≤ row'.send.una.val) (smax : row'.send.max.val ≤ row.send.max.val)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (hes : ∀ e ∈ es, ∀ z m, e = .sent z m → z.seg.header.flags.rst = true) :
    KarnUnsampled row' inc' := by
  intro f
  have h := KarnUnsampledAt.append (es := es) (active' := row'.karn.active)
    (kseq' := row'.karn.seq.val) (una' := row'.send.una.val) (smax' := row'.send.max.val)
    (old.at (four f)) (fun act => by rw [karn act]; exact ⟨act, rfl⟩) una smax hes
  rw [← stamps, ← agreed, ← log] at h
  exact h

/-- Karn's clause over a step that keeps the marker, SND.UNA, SND.MAX and the
timestamp option, and appends one entry that is no send (`karnUnsampled_frame`). -/
theorem karnUnsampled_snoc {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {e : Entry Msg} (old : KarnUnsampled row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (stamps : row'.agreed.stamps = row.agreed.stamps) (karn : row'.karn = row.karn)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [e])
    (he : ∀ z m, e ≠ .sent z m) : KarnUnsampled row' inc' :=
  karnUnsampled_frame old four stamps (fun _ => karn) (Nat.le_of_eq (by rw [una]))
    (Nat.le_of_eq (by rw [smax])) agreed log (fun e' he' => by
      rw [List.mem_singleton] at he'
      rw [he']
      exact he)

#print axioms karnUnsampled_snoc




/-- **An idle marker before the step.** With the old marker idle, every send of the old log
had a settling entry after it; a step that appends no send keeps that for every send of the
new log, whatever the new marker. -/
theorem karnUnsampled_of_old_idle {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (old : KarnUnsampled row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (stamps : row'.agreed.stamps = row.agreed.stamps)
    (idle : HasFourTuple row.state → row.agreed.stamps = .Off → row.karn.active = false)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (hes : ∀ e ∈ es, ∀ z m, e ≠ .sent z m) : KarnUnsampled row' inc' := by
  intro f off i s n his hss hsoi hlen hne
  rw [stamps] at off
  rw [log] at his hss hsoi hne
  rw [agreed] at hss hsoi hne
  have hilt : i < (entries inc.log).length := lt_of_sent_append hes his
  rw [List.getElem?_append_left hilt] at his
  rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
  rw [sentOnce_append_iff hes hilt] at hsoi
  have act := (old (four f) off i s n his hss hsoi hlen (fun e => hne (e.append es))).1
  rw [idle (four f) off] at act
  cases act

#print axioms karnUnsampled_of_old_idle

/-- A segment sent once in a log with an entry appended was sent once before it. -/
theorem sentOnce_of_snoc {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    {i : Nat} (hi : i < tr.length) {s : Tx} (h : sentOnce a (tr ++ [e]) i s) :
    sentOnce a tr i s := by
  intro j hj hji z m hzj hss y hocc hout
  apply h j (by simp only [List.length_append, List.length_singleton]; omega) hji z m
    (by rwa [List.getElem?_append_left hj]) (by rwa [List.take_append_of_le_length (Nat.le_of_lt hj)])
    y hocc
  intro l hl1 hl2
  have hle : l ≤ tr.length := by omega
  rw [List.take_append_of_le_length hle]
  exact hout l hl1 hl2

/-- **Karn's clause over a send** (`output.rs` `sent_karn`, RFC 6298 section 3). With
Timestamps off, a send `tx` from stream position `seq` is one of:
* a retransmission (below SND.MAX), which clears the marker: it retransmits an outstanding
  position (`retx`), so it settles every earlier send, and it is not itself sent once
  (`notOnce`);
* a send that keeps the marker, of new data only (`newOnly`) when it occupies sequence space
  and with an active marker whose end is at most SND.MAX (`markEnd`);
* a send of new data that starts the marker on itself: the new marker's last octet is one
  the send occupies. -/
theorem karnUnsampled_sent {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {tx : Tx} {more : SendMore} {seq : Nat} (old : KarnUnsampled row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (stamps : row'.agreed.stamps = row.agreed.stamps)
    (una : row'.send.una = row.send.una)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.sent tx more])
    (karn : row'.agreed.stamps = .Off →
      (seq < row.send.max.val ∧
          (∃ y', retransmits inc.agreed (proj (entries inc.log)) tx.seg y' = true) ∧
          ¬ sentOnce inc.agreed (entries inc.log ++ [.sent tx more]) (entries inc.log).length tx) ∨
        (row'.karn = row.karn ∧ (0 < tx.seg.segLen → row.karn.active = true) ∧
          (∀ y : Nat, row'.send.una.val ≤ y → y < row'.send.max.val →
            occupies tx.seg (UInt32.ofNat y) = true → row.send.max.val ≤ y)) ∨
        (row.karn.active = false ∧ row'.karn.active = true ∧
          occupies tx.seg (UInt32.ofNat (row'.karn.seq.val - 1)) = true))
    (markEnd : row.karn.active = true → row.karn.seq.val ≤ row.send.max.val) :
    KarnUnsampled row' inc' := by
  intro f off i s n his hss hsoi hlen hne
  have hcase := karn off
  rw [stamps] at off
  rw [log] at his hss hsoi hne
  rw [agreed] at hss hsoi hne
  have hlt : i < (entries inc.log ++ [Entry.sent tx more]).length :=
    (List.getElem?_eq_some_iff.mp his).1
  simp only [List.length_append, List.length_singleton] at hlt
  rcases Nat.lt_or_ge i (entries inc.log).length with hilt | hige
  · -- an earlier send
    rw [List.getElem?_append_left hilt] at his
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
    have hsoi' := sentOnce_of_snoc hilt hsoi
    have hne' : ¬ KarnEv inc.agreed (entries inc.log) i := fun e => hne (e.append _)
    obtain ⟨act, hy⟩ := old (four f) off i s n his hss hsoi' hlen hne'
    rcases hcase with ⟨_, ⟨y', hy'⟩, _⟩ | ⟨kept, _⟩ | ⟨idle, _⟩
    · exfalso
      apply hne
      refine Or.inr ⟨(entries inc.log).length, .sent tx more, hilt,
        by simp only [List.length_append, List.length_singleton]; omega, by simp, y', ?_⟩
      rw [List.take_left' rfl]
      exact hy'
    · refine ⟨by rw [kept]; exact act, fun y hy1 hy2 hyocc hlt' => ?_⟩
      rw [kept] at hlt' ⊢
      rw [una] at hy1
      exact hy y hy1 (Nat.lt_of_lt_of_le hlt' (markEnd act)) hyocc hlt'
    · rw [idle] at act; cases act
  · -- the new send
    have hieq : i = (entries inc.log).length := by omega
    subst hieq
    have last : (entries inc.log ++ [Entry.sent tx more])[(entries inc.log).length]? =
        some (.sent tx more) := by simp
    rw [last] at his
    simp only [Option.some.injEq, Entry.sent.injEq] at his
    obtain ⟨rfl, rfl⟩ := his
    rcases hcase with ⟨_, _, notOnce⟩ | ⟨kept, active, newOnly⟩ | ⟨_, act', occ⟩
    · exact absurd hsoi notOnce
    · have act := active hlen
      refine ⟨by rw [kept]; exact act, fun y hy1 hy2 hyocc hlt' => ?_⟩
      have h1 := newOnly y hy1 hy2 hyocc
      rw [kept] at hlt'
      have h2 := markEnd act
      omega
    · exact ⟨act', fun _ _ _ _ _ => occ⟩

#print axioms karnUnsampled_sent

/-- Karn's clause over a send that occupies no sequence space (an empty ACK, a reset) and
keeps the marker, SND.UNA, SND.MAX and the timestamp option. -/
theorem karnUnsampled_snoc_empty {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {tx : Tx} {more : SendMore} (old : KarnUnsampled row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (stamps : row'.agreed.stamps = row.agreed.stamps) (karn : row'.karn = row.karn)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.sent tx more])
    (empty : tx.seg.segLen = 0) : KarnUnsampled row' inc' := by
  intro f off i s n his hss hsoi hlen hne
  rw [stamps] at off
  rw [log] at his hss hsoi hne
  rw [agreed] at hss hsoi hne
  have hlt : i < (entries inc.log ++ [Entry.sent tx more]).length :=
    (List.getElem?_eq_some_iff.mp his).1
  simp only [List.length_append, List.length_singleton] at hlt
  rcases Nat.lt_or_ge i (entries inc.log).length with hilt | hige
  · rw [List.getElem?_append_left hilt] at his
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
    obtain ⟨act, hy⟩ := old (four f) off i s n his hss (sentOnce_of_snoc hilt hsoi) hlen
      (fun e => hne (e.append _))
    refine ⟨by rw [karn]; exact act, fun y hy1 hy2 hyocc hlt' => ?_⟩
    rw [karn] at hlt' ⊢
    rw [una] at hy1
    rw [smax] at hy2
    exact hy y hy1 hy2 hyocc hlt'
  · have hieq : i = (entries inc.log).length := by omega
    subst hieq
    have last : (entries inc.log ++ [Entry.sent tx more])[(entries inc.log).length]? =
        some (.sent tx more) := by simp
    rw [last] at his
    simp only [Option.some.injEq, Entry.sent.injEq] at his
    obtain ⟨rfl, rfl⟩ := his
    omega

#print axioms karnUnsampled_snoc_empty

/-! ## `last_send_sync` producers -/

theorem lastSendLe_of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : LastSendLe row inc := fun four => absurd four h

/-- A log with no segment with text. -/
theorem lastSendLe_of_none {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : lastTextSendAt (entries inc.log) = none) : LastSendLe row inc := fun _ t0 ht => by
  rw [h] at ht; cases ht

/-- The general step: the new log's last segment with text is the old one's, or no later
than the new `last_send`; `last_send` does not move back. -/
theorem lastSendLe_of {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : LastSendLe row inc) (four : HasFourTuple row'.state → HasFourTuple row.state)
    (mono : row.incarnation.last_send.val ≤ row'.incarnation.last_send.val)
    (text : ∀ t0, lastTextSendAt (entries inc'.log) = some t0 →
      lastTextSendAt (entries inc.log) = some t0 ∨ t0 ≤ row'.incarnation.last_send.val) :
    LastSendLe row' inc' := fun f t0 ht => by
  rcases text t0 ht with same | le
  · exact Nat.le_trans (old (four f) t0 same) mono
  · exact le

/-- The same `last_send` against a log whose segments with text are kept. -/
theorem lastSendLe_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : LastSendLe row inc) (four : HasFourTuple row'.state → HasFourTuple row.state)
    (last : row'.incarnation.last_send = row.incarnation.last_send)
    (text : lastTextSendAt (entries inc'.log) = lastTextSendAt (entries inc.log)) :
    LastSendLe row' inc' :=
  lastSendLe_of old four (by rw [last]) (fun t0 ht => Or.inl (text ▸ ht))

/-- Appending entries with no segment sent keeps the log's last segment with text. -/
theorem lastTextSendAt_append_quiet (tr es : List (Entry Msg)) (q : ∀ e ∈ es, Quiet e) :
    lastTextSendAt (tr ++ es) = lastTextSendAt tr := by
  unfold lastTextSendAt
  rw [append_quiet_of_snoc (fun tr => txs (proj tr)) txs_snoc_quiet tr es q]

/-! ## The reaction frame

An arrival's reaction entries after its segment (an RTT sample, an urgent
report, a congestion record, a `cwndReduced`, a loss detection) are no timer
expiry, arrival or path-MTU event. Every `RowRecovery` log observer that reads
none of them is unchanged across them; a loss detection moves NewReno's
recovery end, the loss episode and the timer-resent observer, so those three
belong to the loss-entry step. -/

/-- The reaction entries of a processed arrival (`ReactEntry` of
`TcpLayerTopDataGeneralGoAckObs`, unfolded) are reaction entries. -/
theorem reaction_of_react {e : Entry Msg}
    (h : (∃ t r, e = .rtt t r) ∨ (∃ t n, e = .report t (.urgent n)) ∨
      (∃ t c, e = .congestion t c) ∨ (∃ t, e = .wire (.cwndReduced t)) ∨
      (∃ t y, e = .lossDetected t y)) : Reaction e := by
  rcases h with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩
  · exact Or.inl ⟨Or.inl rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ h => by cases h)⟩
  · exact Or.inl ⟨Or.inl rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ h => by cases h)⟩
  · exact Or.inl ⟨Or.inl rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ h => by cases h)⟩
  · exact Or.inl ⟨Or.inr ⟨t, rfl⟩, (fun _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ h => by cases h)⟩
  · exact Or.inr ⟨t, y, rfl⟩

theorem Reaction.not_timer {e : Entry Msg} (r : Reaction e) : ∀ t, e ≠ .timerExpired t := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact q.2.1
  · intro t' h; cases h

theorem Reaction.not_received {e : Entry Msg} (r : Reaction e) : ∀ x m, e ≠ .received x m := by
  rcases r with q | ⟨t, y, rfl⟩
  · rintro x m rfl
    rcases q.1 with ev | ⟨t, h⟩
    · simp [Entry.event?] at ev
    · cases h
  · intro x m h; cases h

/-- A reaction entry logs no path-MTU event (the form `RowPathCong.of_append`
takes). -/
theorem Reaction.not_pathMtu {e : Entry Msg} (r : Reaction e) :
    ∀ t n, e ≠ .wire (.pathMtuReduced t n) ∧ e ≠ .wire (.pathMtuConfirmed t n) := by
  intro t n
  rcases r with q | ⟨t', y, rfl⟩
  · rcases q.1 with ev | ⟨t', rfl⟩
    · constructor
      · rintro rfl; simp [Entry.event?] at ev
      · rintro rfl; simp [Entry.event?] at ev
    · constructor
      · intro h; cases h
      · intro h; cases h
  · constructor
    · intro h; cases h
    · intro h; cases h

/-- A run of reaction entries with no loss detection is quiet. -/
theorem quiet_of_reaction {es : List (Entry Msg)} (react : ∀ e ∈ es, Reaction e)
    (noLoss : ¬ ∃ t y, Entry.lossDetected t y ∈ es) : ∀ e ∈ es, Quiet e := by
  intro e he
  rcases react e he with q | ⟨t, y, rfl⟩
  · exact q
  · exact absurd ⟨t, y, he⟩ noLoss

theorem deferredRtoOrigin_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact deferredRtoOrigin_snoc_quiet a tr e q
  · unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ourSyns_snoc_reaction (tr : List (Entry Msg)) (e : Entry Msg) (r : Reaction e) :
    ourSyns (proj (tr ++ [e])) = ourSyns (proj tr) := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact ourSyns_snoc_quiet tr e q
  · rw [proj_snoc_none tr _ rfl]

theorem established_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : established a (proj (tr ++ [e])) = established a (proj tr) := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact established_snoc_quiet a tr e q
  · rw [proj_snoc_none tr _ rfl]

theorem txs_snoc_reaction (tr : List (Entry Msg)) (e : Entry Msg) (r : Reaction e) :
    txs (proj (tr ++ [e])) = txs (proj tr) := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact txs_snoc_quiet tr e q
  · rw [proj_snoc_none tr _ rfl]

theorem lastTextSendAt_append_reaction (tr es : List (Entry Msg)) (r : ∀ e ∈ es, Reaction e) :
    lastTextSendAt (tr ++ es) = lastTextSendAt tr := by
  unfold lastTextSendAt
  rw [append_reaction_of_snoc (fun tr => txs (proj tr)) txs_snoc_reaction tr es r]

theorem probesAnswered_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : probesAnswered a (proj (tr ++ [e])) = probesAnswered a (proj tr) := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact probesAnswered_snoc_quiet' a tr e q
  · rw [proj_snoc_none tr _ rfl]

theorem peerSyn_snoc_reaction (tr : List (Entry Msg)) (e : Entry Msg) (r : Reaction e) :
    peerSyn (proj (tr ++ [e])) = peerSyn (proj tr) := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact peerSyn_snoc_quiet' tr e q
  · rw [proj_snoc_none tr _ rfl]

/-- Reaction entries (quiet entries and loss detections) are calm while `y` stays the oldest
RTO position. -/
theorem Calm.of_reaction {a : Agreed} {tr es : List (Entry Msg)} (r : ∀ e ∈ es, Reaction e) :
    Calm a tr es := by
  have rt : ∀ n, ∀ e ∈ es.take n, Reaction e := fun n e he => r e (List.mem_of_mem_take he)
  exact ⟨fun n => append_reaction_of_snoc (fun tr => sndState a (proj tr))
      (fun tr e q => sndState_snoc_reaction a tr e q) _ _ (rt n),
    fun e he x m h _ => (r e he).not_received x m h,
    fun n => append_reaction_of_snoc _ (deferredRtoOrigin_snoc_reaction a) _ _ (rt n),
    fun y hpos n => ⟨(rto_append_reaction a tr _ (rt n) y hpos).1,
      (rto_append_reaction a tr _ (rt n) y hpos).2.1⟩⟩

/-- **The reaction frame.** `RowRecovery.append_quiet` for a run of reaction
entries: without a loss detection the run is quiet; with one, the fields that
read no loss detection (the RTO position, origin and count, the post-RTO
RecoveryPoint, the deferred origin, our SYNs) carry over, and NewReno's end,
the Limited Transmit bound and the timer-resent record come from the
loss-entry step (`loss`). -/
theorem RowRecovery.append_reaction {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (next : row'.send.next = row.send.next)
    (recover : row'.congestion.recover = row.congestion.recover)
    (limited : row'.send_cold.limited_sent = row.send_cold.limited_sent)
    (since : row'.retrans.retry_since = row.retrans.retry_since)
    (count : row'.retrans.retransmissions = row.retrans.retransmissions)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ es) (react : ∀ e ∈ es, Reaction e)
    (synSent : row'.state = .SynSent → row.state = .SynSent)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (karnUnsampled : KarnUnsampled row inc → KarnUnsampled row' inc')
    (rtoEst : RtoEst row inc → RtoEst row' inc')
    (lastSend : LastSendLe row inc → LastSendLe row' inc')
    (origin : DeferredOriginRowInv row inc → DeferredOriginRowInv row' inc')
    (sinceFar : UnaSinceFar row → UnaSinceFar row')
    (flightCover : FlightCover row inc → FlightCover row' inc')
    (resentEnd : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (loss : (∃ t y, Entry.lossDetected t y ∈ es) →
      (HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
        (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
          e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
          row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
          (row'.congestion.recover.val + 1 ≤ row'.send.max.val ∨
            (row'.send.una.val = row'.send.max.val ∧ row'.congestion.recover.val = row'.send.una.val ∧
            row'.congestion.recovery ≠ .Fast))) ∧
        (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
          row'.congestion.recover.val + 1 < row'.send.una.val)) ∧
      (HasFourTuple row'.state → established inc'.agreed inc'.proto = true →
        (lossEpisode inc'.agreed (entries inc'.log)).1 = none →
        dupAcks inc'.agreed (entries inc'.log) < 3 →
        limitedSent inc'.agreed (entries inc'.log) ≤ row'.send_cold.limited_sent.val) ∧
      ResentSync row' inc')
    (fastGate : FastGate row inc → FastGate row' inc')
    (fin : row'.send.fin = row.send.fin := by rr_keep)
    (rxt : row'.send_cold.rxt = row.send_cold.rxt := by rr_keep)
    (resend : row'.incarnation.resend = row.incarnation.resend := by rr_keep)
    (roundCold : RoundColdKept row row' := by
      exact ⟨by rr_keep, by rr_keep, by rr_keep, by rr_keep, by rr_keep⟩)
    (repair : row'.congestion.repair = row.congestion.repair := by rr_keep)
    (lossRounds : (∃ t y, Entry.lossDetected t y ∈ es) → SpecRound row' inc')
    (advised : row'.retrans.r1_advised = row.retrans.r1_advised := by rr_keep)
    (settings : row'.settings.reports = row.settings.reports := by rr_keep)
    (window : row'.send.window = row.send.window := by rr_keep)
    (probeSince : row'.retrans.probe_since = row.retrans.probe_since := by rr_keep)
    (answered : row'.probe_answered = row.probe_answered := by rr_keep)
    (iwRow : TcpLayerTopRowIwCount.IwCount row inc' → TcpLayerTopRowIwCount.IwCount row' inc' := by iw_row)
    (ltRow : TcpLayerTopRowIwCount.LtCredit row inc' → TcpLayerTopRowIwCount.LtCredit row' inc' := by lt_row) :
    RowRecovery row' inc' := by
  have r1 : R1Row row' inc' := by
    refine h.r1.of_received four iss una smax next handoff agreed log
      (fun e he => (react e he).not_timer)
      (fun e he z n hs => by
        rcases react e he with q | ⟨t, y, rfl⟩
        · exact q.not_sent z n hs
        · cases hs)
      (fun _ g => by rw [una, recover, recovery]; exact g)
      (fun _ pa => ?_) (fun s => ?_) ?_
      (Or.inl (fun k st => sameR1Stall_append_calm (Calm.of_reaction react) st))
      (fun _ adv on => ⟨by rw [← advised]; exact adv, by rw [← settings]; exact on⟩)
      (h.r1.clock.of_same four iss una smax handoff window probeSince answered count)
    · have e : probesAnswered inc'.agreed (proj (entries inc'.log)) =
          probesAnswered inc.agreed (proj (entries inc.log)) := by
        rw [agreed, log, append_reaction_of_snoc (fun tr => probesAnswered inc.agreed (proj tr))
          (probesAnswered_snoc_reaction inc.agreed) _ _ react]
      exact e.symm.trans pa
    · change (peerSyn (proj (entries inc'.log))).isSome = true
      rw [log, append_reaction_of_snoc (fun tr => peerSyn (proj tr)) peerSyn_snoc_reaction _ _
        react]
      exact s
    · change ourSyns (proj (entries inc'.log)) = ourSyns (proj (entries inc.log))
      rw [log, append_reaction_of_snoc (fun tr => ourSyns (proj tr)) ourSyns_snoc_reaction _ _
        react]
  by_cases hl : ∃ t y, Entry.lossDetected t y ∈ es
  · obtain ⟨hnew, hlim, hres⟩ := loss hl
    refine ⟨hnew, hlim, ?_, ?_, ?_, ?_, karnUnsampled h.karn_unsampled, rtoEst h.rto_est_sync,
      lastSend h.last_send_sync,
      fun f => origin (h.deferred_origin (four f)), sinceFar h.una_since_far,
      flightCover h.flight_cover, hres,
      DupIdle.of_same h.dup_idle four una smax (Or.inl (by
        rw [agreed, log, append_reaction_of_snoc _ (dupAcks_snoc_reaction inc.agreed) _ _ react])), fastGate h.fast_gate,
      h.go_back.of_step_quiet (fun hf hlt _ => ⟨four hf, by rw [← next, ← smax]; exact hlt,
          Nat.le_of_eq (by rw [una]), Nat.le_of_eq (by rw [next])⟩) agreed es log
        (fun e he t => (react e he).not_timer t),
      h.go_back_pending.of_step (fun hf _ => ⟨four hf, Nat.le_of_eq (by rw [next]),
          Nat.le_of_eq (by rw [smax]), iss, Nat.le_of_eq (by rw [una])⟩) agreed es log
        (fun e he z n hs => by
          rcases react e he with q | ⟨t, y, rfl⟩
          · exact q.not_sent z n hs
          · cases hs)
        (fun hs => by
          change (ourSyns (proj (entries inc'.log))).any (·.isSynAck) = false
          rw [log, append_reaction_of_snoc (fun tr => ourSyns (proj tr)) ourSyns_snoc_reaction _ _
            react]
          exact hs),
      (h.rxt_high.of_step four una (Nat.le_of_eq (by rw [smax]))
      (fun p hp => by rw [fin]; exact hp) rxt).append_nosent agreed es
        log (fun e he z n hs => by
          rcases react e he with q | ⟨t, y, rfl⟩
          · exact q.not_sent z n hs
          · cases hs),
      h.lost_owed.of_same four una smax resend recovery, lossRounds hl, r1,
      iwRow (h.iw_count.of_log (iwLogKept_append_silent agreed log (fun e he =>
        (react e he).elim Quiet.silent (fun ⟨_, _, hy⟩ => by subst hy; exact Or.inl rfl)))),
      ltRow (h.lt_credit.of_log (ltLogKept_append_ltQuiet agreed log (fun e he =>
        (react e he).elim Quiet.ltQuiet (fun ⟨_, _, hy⟩ => by
          subst hy; exact ⟨Or.inl rfl, fun _ hc => by cases hc⟩))))⟩
    · intro hf hflight
      rw [una, smax] at hflight
      obtain ⟨hpos, hsince, hcount⟩ := h.retrans_origin_sync (four hf) hflight
      obtain ⟨p1, p2, p3⟩ := rto_append_reaction inc.agreed (entries inc.log) es react _ hpos
      rw [agreed, log, una, since, count, p1, p2, p3]
      exact ⟨rfl, hsince, hcount⟩
    · intro hf hsyn rp hrp
      rw [agreed, log,
        append_reaction_of_snoc _ (rtoRecoveryPoint_snoc_reaction inc.agreed) _ _ react] at hrp
      rw [una, smax, recover]
      rw [iss, smax] at hsyn
      exact h.rto_sync (four hf) hsyn rp hrp
    · intro hf hidle
      rw [una, smax] at hidle
      obtain ⟨hdef, hnone⟩ := h.handoff_sync (four hf) hidle
      have hd : deferredRtoOrigin inc'.agreed (entries inc'.log) =
          deferredRtoOrigin inc.agreed (entries inc.log) := by
        rw [agreed, log,
          append_reaction_of_snoc _ (deferredRtoOrigin_snoc_reaction inc.agreed) _ _ react]
      rw [handoff, hd, una, since, count]
      refine ⟨fun held => ?_, hnone⟩
      obtain ⟨o, ho, hseq, htime, hpos, hcount⟩ := hdef held
      obtain ⟨p1, _, p3⟩ := rto_append_reaction inc.agreed (entries inc.log) es react _ hpos
      rw [agreed, log, p1, p3]
      exact ⟨o, ho, hseq, htime, rfl, hcount⟩
    · intro hst hsyns
      have hs : ourSyns inc'.proto = ourSyns inc.proto := by
        change ourSyns (proj (entries inc'.log)) = ourSyns (proj (entries inc.log))
        rw [log, append_reaction_of_snoc (fun tr => ourSyns (proj tr)) ourSyns_snoc_reaction _ _
          react]
      rw [hs] at hsyns
      rw [recovery]
      exact h.syn_resent_timeout (synSent hst) hsyns
  · exact h.append_quiet four iss una smax next recover limited since count handoff agreed log
      (quiet_of_reaction react hl) synSent recovery karnUnsampled rtoEst lastSend origin
      sinceFar flightCover resentEnd fastGate fin rxt resend roundCold repair
      (fun _ a s => ⟨by rw [← advised]; exact a, by rw [← settings]; exact s⟩) window probeSince
      answered iwRow ltRow

/-- The row parts the recovery record reads that the receive tail of a
processed arrival keeps (`heard`, `note_timestamp`, the ECN echo, `arrive_text`,
the ACK and owes bits): the send side, the congestion and cold send state, the
retransmission, Karn and RTT state, the agreement, `last_send` and the ECN
timer hold. -/
structure TailKeep {Bf Rn : Type} (row row' : conn.Conn Bf Rn) : Prop where
  send : row'.send = row.send
  cong : row'.congestion = row.congestion
  cold : row'.send_cold = row.send_cold
  retrans : row'.retrans = row.retrans
  karn : row'.karn = row.karn
  rtt : row'.rtt = row.rtt
  agreed : row'.agreed = row.agreed
  lastSend : row'.incarnation.last_send = row.incarnation.last_send
  hold : row'.ecn.timer_hold = row.ecn.timer_hold

theorem TailKeep.refl {Bf Rn : Type} (row : conn.Conn Bf Rn) : TailKeep row row :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TailKeep.trans {Bf Rn : Type} {a b c : conn.Conn Bf Rn} (h1 : TailKeep a b)
    (h2 : TailKeep b c) : TailKeep a c :=
  ⟨h2.send.trans h1.send, h2.cong.trans h1.cong, h2.cold.trans h1.cold,
    h2.retrans.trans h1.retrans, h2.karn.trans h1.karn, h2.rtt.trans h1.rtt,
    h2.agreed.trans h1.agreed, h2.lastSend.trans h1.lastSend, h2.hold.trans h1.hold⟩

/-- `FastGate` across a step that keeps what `TailKeep` reads, the resend owed and the
`COLD_LIMITED` bit, against the same log. -/
theorem FastGate.of_tailKeep {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : FastGate row inc) (four : HasFourTuple row'.state → HasFourTuple row.state)
    (state : row'.state = .SynSent ↔ row.state = .SynSent) (k : TailKeep row row')
    (resend : row'.incarnation.resend = row.incarnation.resend)
    (limited : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0) : FastGate row' inc :=
  h.of_same four state (by rw [k.send]) (by rw [k.send]) (by rw [k.cong]) (by rw [k.cong])
    (by rw [k.cong]) (by rw [k.agreed]) resend (by rw [k.cold]) (by rw [k.cold]) (by rw [k.cold])
    (by rw [k.cold]) (fun _ _ he => ⟨he, id⟩) limited

/-- **The tail frame.** The receive tail of a processed arrival keeps
every row part the record reads (`TailKeep`); the retransmission timer is kept, or set to `seq.FAR` on
entering TIME-WAIT. A row that leaves the live states had no hand-off
pending (`nonLive`). The log is unchanged. `RowPathCong.of_same` and
`RowSackCong.of_same_hist` are the frames of the other two records. -/
theorem RowRecovery.of_tail {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowRecovery row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (synSent : row'.state = .SynSent → row.state = .SynSent)
    (live : row'.state ≠ .Closed → row'.state ≠ .Listen → row'.state ≠ .TimeWait →
      row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .TimeWait)
    (nonLive : (row'.state = .Closed ∨ row'.state = .Listen ∨ row'.state = .TimeWait) →
      row.retrans.first_handoff = .None)
    (finAcked : row'.state = .FinWait2 → row.retrans.first_handoff = .None)
    (k : TailKeep row row')
    (timer : row'.timers.retransmit = row.timers.retransmit ∨
      (row'.state = .TimeWait ∧ row'.timers.retransmit = seq.FAR))
    (fastGate : FastGate row inc → FastGate row' inc)
    (resend : row'.incarnation.resend = row.incarnation.resend := by rr_keep)
    (settings : row'.settings.reports = row.settings.reports := by rr_keep)
    (answered : row'.probe_answered = row.probe_answered := by rr_keep)
    (iwRow : TcpLayerTopRowIwCount.IwCount row inc → TcpLayerTopRowIwCount.IwCount row' inc := by iw_row)
    (ltRow : TcpLayerTopRowIwCount.LtCredit row inc → TcpLayerTopRowIwCount.LtCredit row' inc := by lt_row) :
    RowRecovery row' inc := by
  have r1 : R1Row row' inc :=
    h.r1.append_quiet (es := []) four (by rw [k.send]) (by rw [k.send]) (by rw [k.send])
      (by rw [k.send]) (by rw [k.cong]) (by rw [k.cong]) (by rw [k.retrans])
      rfl (by simp) (by simp)
      (fun _ a s => ⟨by rw [← k.retrans]; exact a, by rw [← settings]; exact s⟩)
      (fun c => c.of_same four (by rw [k.send]) (by rw [k.send]) (by rw [k.send])
        (by rw [k.retrans]) (by rw [k.send]) (by rw [k.retrans]) answered (by rw [k.retrans]))
  have rxtHigh : RxtHigh row' inc := h.rxt_high.of_step four (by rw [k.send])
    (Nat.le_of_eq (by rw [k.send])) (fun p hp => by rw [k.send]; exact hp) (by rw [k.cold])
  have lostFast : LostFast row' := h.lost_owed.of_same four (by rw [k.send]) (by rw [k.send])
    resend (by rw [k.cong])
  obtain ⟨send, cong, cold, retrans, karn, rtt, agreed, lastSend, hold⟩ := k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastGate h.fast_gate,
    h.go_back.of_same four send rfl [] (by simp) (by simp),
    h.go_back_pending.of_step (fun hf _ => ⟨four hf, Nat.le_of_eq (by rw [send]),
      Nat.le_of_eq (by rw [send]), by rw [send], Nat.le_of_eq (by rw [send])⟩) rfl [] (by simp)
      (by simp) id, rxtHigh, lostFast,
    specRound_append_kept (es := []) h.spec_round four
      (by rw [cong]) (by rw [cong]) (by rw [send]) (by unfold RoundColdKept; rw [cold]; simp) resend
      rfl (List.append_nil _).symm id id (fun _ impossible => nomatch impossible), r1, iwRow h.iw_count, ltRow h.lt_credit⟩
  · intro hf; rw [send, cong]; exact h.newreno_sync (four hf)
  · intro hf; rw [cold]; exact h.limited_sync (four hf)
  · intro hf; rw [send, retrans]; exact h.retrans_origin_sync (four hf)
  · intro hf; rw [send, cong]; exact h.rto_sync (four hf)
  · intro hf; rw [send, retrans]; exact h.handoff_sync (four hf)
  · intro hst; rw [cong]; exact h.syn_resent_timeout (synSent hst)
  · intro hf; rw [agreed, karn, send]; exact h.karn_unsampled (four hf)
  · intro hf; rw [rtt]; exact h.rto_est_sync (four hf)
  · intro hf; rw [lastSend]; exact h.last_send_sync (four hf)
  · intro hf
    have d := h.deferred_origin (four hf)
    refine ⟨fun c l t idle armed hh => ?_, fun fl => ?_, fun nl => ?_, fun fw => ?_,
      d.syn_prefix_sync, fun hf' idle held o ho => ?_,
      d.idle_probe_far.of_send four send (by rw [retrans]) (by rw [retrans])⟩
    · obtain ⟨c0, l0, t0⟩ := live c l t
      rw [send] at idle
      rw [hold] at hh
      rw [retrans]
      have armed0 : row.timers.retransmit ≠ seq.FAR := by
        rcases timer with e | ⟨tw, -⟩
        · rw [← e]; exact armed
        · exact absurd tw t
      exact d.unheld_deferred c0 l0 t0 idle armed0 hh
    · rw [send] at fl
      rw [retrans]
      exact d.flight_no_handoff fl
    · rw [retrans]
      exact nonLive nl
    · rw [retrans]
      exact finAcked fw
    · rw [send] at idle
      rw [retrans] at held
      rcases d.idle_probe_sync (four hf') idle held o ho with typed | ⟨p, ps, far⟩
      · left
        rw [send, retrans]
        exact typed
      · right
        refine ⟨p, by rw [retrans]; exact ps, ?_⟩
        rcases timer with e | ⟨-, f⟩
        · rw [e]; exact far
        · exact f
  · intro hf hcase hs
    rw [send, retrans] at hcase
    rw [retrans] at hs
    rcases timer with e | ⟨-, f⟩
    · rw [e]; exact h.una_since_far (four hf) hcase hs
    · exact f
  · exact flightCover_of_same h.flight_cover four send (by rw [cold]) rfl
      ⟨[], (List.append_nil _).symm⟩
  · exact h.resent_sync.of_same four (by rw [send]) (by rw [send]) (by rw [send]) (by rw [cold])
      (by rw [cong]) (fun _ => rfl) (fun _ => rfl)
  · exact DupIdle.of_same h.dup_idle four (by rw [send]) (by rw [send]) (Or.inl rfl)

/-- **The tail frame on a row whose tail keeps its state** (the rows that
already took the peer's FIN: CLOSE-WAIT, CLOSING, LAST-ACK, TIME-WAIT): a
TIME-WAIT row has no hand-off pending by its own record
(`DeferredOriginRowInv.non_live_no_handoff`). -/
theorem RowRecovery.of_tail_state {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowRecovery row inc) (four : HasFourTuple row.state)
    (state : row'.state = row.state) (k : TailKeep row row')
    (timer : row'.timers.retransmit = row.timers.retransmit ∨
      (row'.state = .TimeWait ∧ row'.timers.retransmit = seq.FAR))
    (fastGate : FastGate row inc → FastGate row' inc)
    (resend : row'.incarnation.resend = row.incarnation.resend := by rr_keep)
    (settings : row'.settings.reports = row.settings.reports := by rr_keep)
    (answered : row'.probe_answered = row.probe_answered := by rr_keep)
    (iwRow : TcpLayerTopRowIwCount.IwCount row inc → TcpLayerTopRowIwCount.IwCount row' inc := by iw_row)
    (ltRow : TcpLayerTopRowIwCount.LtCredit row inc → TcpLayerTopRowIwCount.LtCredit row' inc := by lt_row) :
    RowRecovery row' inc :=
  h.of_tail (fun _ => four) (fun hs => by rw [← state]; exact hs)
    (fun c l t => by rw [state] at c l t; exact ⟨c, l, t⟩)
    (fun nl => by rw [state] at nl; exact (h.deferred_origin four).non_live_no_handoff nl)
    (fun fw => by rw [state] at fw; exact (h.deferred_origin four).fin_acked_no_handoff fw)
    k timer fastGate resend settings answered iwRow ltRow

#print axioms lastSendLe_of
#print axioms RowRecovery.of_tail
#print axioms RowRecovery.of_tail_state
#print axioms RowRecovery.append_reaction
#print axioms karnUnsampled_snoc
#print axioms lastSendLe_of_same
#print axioms karnUnsampled_of_stamps
#print axioms rtoEst_of_same
/-- **`DupIdle` across an arrival.** An ACK of new data restarts the count; any other arrival
keeps SND.UNA and SND.MAX, so with nothing outstanding after it nothing was outstanding before it
(the spec's SND.UNA = SND.NXT there): no duplicate is counted and the old count was zero. The
reaction entries after the receipt keep the count. -/
theorem DupIdle.received {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : DupIdle row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat row.send.max.val)
    (kept : acksNew inc.agreed (proj (entries inc.log)) x = false →
      row'.send.una = row.send.una ∧ row'.send.max = row.send.max)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) : DupIdle row' inc' := by
  intro hf hidle
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  rw [agreed, hlog, append_reaction_of_snoc _ (dupAcks_snoc_reaction inc.agreed) _ _ react,
    dupAcks_snoc_received]
  cases hack : acksNew inc.agreed (proj (entries inc.log)) x
  · obtain ⟨hu', hm'⟩ := kept hack
    rw [hu', hm'] at hidle
    have hdup : isDuplicateAck inc.agreed (proj (entries inc.log)) x = false := by
      unfold isDuplicateAck
      simp [hu, hnxt, hidle]
    simp only [Bool.false_eq_true, ↓reduceIte, hdup]
    exact h (four' hf) hidle
  · rfl

end TcpLayerTopRowRecovery
