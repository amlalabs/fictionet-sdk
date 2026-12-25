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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

namespace TcpLayerTopRowRecovery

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
    (resentEnd : row'.send_cold.timer_resent = row.send_cold.timer_resent)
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
    (ltRow : TcpLayerTopRowIwCount.LtCredit row inc' → TcpLayerTopRowIwCount.LtCredit row' inc' := by lt_row)
    (timerStart : TimerStart row inc → TimerStart row' inc' := by timer_keep)
    (holdStart : HoldStart row inc → HoldStart row' inc' := by hold_keep) :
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
        exact hs)
      (.of_silent agreed es log (fun e he => (quiet e he).1)),
    (h.rxt_high.of_step four una (Nat.le_of_eq (by rw [smax]))
      (fun p hp => by rw [fin]; exact hp) rxt).append_nosent agreed es
      log (fun e he => (quiet e he).not_sent),
    h.lost_owed.of_same four una smax resend recovery,
    specRound_append_quiet h.spec_round four recovery repair una roundCold resend agreed log quiet,
    h.r1.append_quiet four iss una smax next recover recovery handoff agreed log quiet advisedKept
      (fun c => c.of_same four iss una smax handoff window probeSince answered count),
    iwRow (h.iw_count.of_log (iwLogKept_append_quiet agreed log quiet)),
    ltRow (h.lt_credit.of_log (ltLogKept_append_quiet agreed log quiet)),
    h.recover_cover.of_same four una smax recover agreed es log (fun e he t => (quiet e he).2.1 t),
    timerStart h.timer_start,
    holdStart h.hold_start⟩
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
    (timerStart : TimerStart row inc → TimerStart row' inc')
    (holdStart : HoldStart row inc → HoldStart row' inc')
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
    LostFast.of_not_lost notLost, specRound_of_rto agreed log quiet, r1, iwCount h.iw_count, ltCredit h.lt_credit,
    RecoverCover.of_recover (Nat.le_of_eq (by rw [smax, recover])), timerStart h.timer_start,
    holdStart h.hold_start⟩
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
    (timerStart : TimerStart row inc → TimerStart row' inc')
    (holdStart : HoldStart row inc → HoldStart row' inc')
    (resentEnd : row'.send_cold.timer_resent = row.send_cold.timer_resent)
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
      (fun hs => by rw [hp]; exact hs) (.of_silent agreed _ log (by simp [Entry.event?])),
    RxtHigh.of_idle (Nat.le_of_eq (by rw [una, smax, idle])),
    h.lost_owed.of_same four una smax resend recovery,
    specRound_lowerDeferred h.spec_round four recovery repair una roundCold resend agreed log, r1,
    iwRow (h.iw_count.of_log (iwLogKept_append_silent agreed log
      (by simp [Silent, Entry.event?]))),
    ltRow (h.lt_credit.of_log (ltLogKept_append_ltQuiet agreed log
      (by simp [LtQuiet, Silent, Entry.event?]))),
    RecoverCover.of_idle (Nat.le_of_eq (by rw [una, smax, idle])), timerStart h.timer_start,
    holdStart h.hold_start⟩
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

#print axioms RowRecovery.append_quiet
#print axioms RowRecovery.backoff
#print axioms newreno_sync_sent
#print axioms retrans_origin_sync_same
#print axioms RowRecovery.lowerDeferred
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
  obtain ⟨send, cong, cold, retrans, karn, rtt, agreed, lastSend, hold, holdEnd⟩ := k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastGate h.fast_gate,
    h.go_back.of_same four send rfl [] (by simp) (by simp),
    h.go_back_pending.of_step (fun hf _ => ⟨four hf, Nat.le_of_eq (by rw [send]),
      Nat.le_of_eq (by rw [send]), by rw [send], Nat.le_of_eq (by rw [send])⟩) rfl [] (by simp)
      (by simp) id (.of_eq rfl rfl), rxtHigh, lostFast,
    specRound_append_kept (es := []) h.spec_round four
      (by rw [cong]) (by rw [cong]) (by rw [send]) (by unfold RoundColdKept; rw [cold]; simp) resend
      rfl (List.append_nil _).symm id id (fun _ impossible => nomatch impossible), r1, iwRow h.iw_count, ltRow h.lt_credit,
    h.recover_cover.of_same four (by rw [send]) (by rw [send]) (by rw [cong]) rfl [] (by simp) (by simp), ?_, ?_⟩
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
  · rcases timer with e | ⟨tw, -⟩
    · refine h.timer_start.of_same (fun f => ⟨four f.1, ?_⟩) (by rw [send]) (by rw [send]) (by rw [retrans])
        (by rw [retrans]) e (by rw [rtt])
      exact (live (fun c => by have g := f.1; rw [c] at g; exact g) (fun c => by have g := f.1; rw [c] at g; exact g)
        f.2).2.2
    · exact ⟨fun f => absurd tw f.2, fun f => absurd tw f.2⟩
  · rcases timer with e | ⟨tw, -⟩
    · refine h.hold_start.of_same (fun f => ⟨four f.1, ?_⟩) (by rw [send]) (by rw [send]) (by rw [retrans])
        e ⟨hold, holdEnd⟩ (by rw [rtt])
      exact (live (fun c => by have g := f.1; rw [c] at g; exact g) (fun c => by have g := f.1; rw [c] at g; exact g)
        f.2).2.2
    · exact .of_not_timed fun f => f.2 tw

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

#print axioms RowRecovery.of_tail
#print axioms RowRecovery.of_tail_state
#print axioms karnUnsampled_of_stamps
end TcpLayerTopRowRecovery
