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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

namespace TcpLayerTopRowRecovery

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

#print axioms synResentTimeout_of_once
#print axioms synResentTimeout_of_timeout
/-! ## `karn_unsampled` and `rto_est_sync` producers -/

theorem rtoEst_of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RtoEst row inc := fun four => absurd four h

/-! ## `last_send_sync` producers -/

theorem lastSendLe_of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : LastSendLe row inc := fun four => absurd four h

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

theorem probesAnswered_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : probesAnswered a (proj (tr ++ [e])) = probesAnswered a (proj tr) := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact probesAnswered_snoc_quiet' a tr e q
  · rw [proj_snoc_none tr _ rfl]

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
          exact hs)
        (.of_silent agreed es log (fun e he => (react e he).elim (fun q => q.1)
          (fun ⟨_, _, hy⟩ => by subst hy; exact Or.inl rfl))),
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
          subst hy; exact ⟨Or.inl rfl, fun _ hc => by cases hc⟩)))),
      h.recover_cover.of_same four una smax recover agreed es log
        (fun e he t => (react e he).not_timer t)⟩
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

theorem TailKeep.refl {Bf Rn : Type} (row : conn.Conn Bf Rn) : TailKeep row row :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms RowRecovery.append_reaction
end TcpLayerTopRowRecovery
