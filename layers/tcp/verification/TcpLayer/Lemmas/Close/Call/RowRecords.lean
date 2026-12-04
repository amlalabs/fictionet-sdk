import TcpLayer.Lemmas.Close.Helpers
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpProtoSpec.Progress
import TcpLayer.Lemmas.Close.Call.Observers
import TcpLayer.Lemmas.Row.Sack.First
/-! # TcpLayerTopCloseCall: the row records over a live CLOSE -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseUserRfc TcpLayerTopCloseUserRfc2 TcpLayerTopCloseReopen
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseCall

/-! ## The row records over a live CLOSE

CLOSE in SYN-RECEIVED, ESTABLISHED or CLOSE-WAIT (RFC 9293 section 3.10.4) queues
the FIN and moves ESTABLISHED to FIN-WAIT-1; the log gains the call, which projects
to `closeRequested`. Every fold the row records read steps through the call
unchanged, so the records carry over to the queued row. -/

private theorem newRenoRecoveryEnd_snoc_close (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    newRenoRecoveryEnd a (tr ++ [Entry.user t .close]) = newRenoRecoveryEnd a tr := by
  unfold newRenoRecoveryEnd prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

private theorem limitedSent_snoc_close (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    limitedSent a (tr ++ [Entry.user t .close]) = limitedSent a tr := by
  unfold limitedSent prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

theorem deferredRtoOrigin_snoc_close (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    deferredRtoOrigin a (tr ++ [Entry.user t .close]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

private theorem earliestOutstanding_snoc_close (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    earliestOutstanding a (proj (tr ++ [Entry.user t .close])) = earliestOutstanding a (proj tr) := by
  unfold earliestOutstanding
  rw [proj_snoc_close_user, sndState_snoc_closeRequested]

private theorem earliestRtoPosition_snoc_close (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    earliestRtoPosition a (tr ++ [Entry.user t .close]) = earliestRtoPosition a tr := by
  simp only [earliestRtoPosition, earliestOutstanding_snoc_close, deferredRtoOrigin_snoc_close]

private theorem ordinaryRtoStallSince_snoc_close (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (y : UInt32) (hpos : earliestRtoPosition a tr = some y) :
    ordinaryRtoStallSince a (tr ++ [Entry.user t .close]) y = ordinaryRtoStallSince a tr y := by
  cases hout : earliestOutstanding a (proj tr) with
  | some z =>
    have hz : z = y := by
      simp only [earliestRtoPosition, hout, Option.some_or] at hpos
      exact Option.some.inj hpos
    subst hz
    unfold ordinaryRtoStallSince
    rw [deferredRtoOrigin_snoc_close, stalledSince_snoc_close a tr t z
      (TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding hout)]
  | none =>
    simp only [earliestRtoPosition, hout, Option.none_or] at hpos
    obtain ⟨o, ho, hseq⟩ := Option.map_eq_some_iff.mp hpos
    unfold ordinaryRtoStallSince
    rw [deferredRtoOrigin_snoc_close, ho]
    simp [Option.filter, hseq]

private theorem retransmissionTimeouts_snoc_close (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (y : UInt32) (hpos : earliestRtoPosition a tr = some y) :
    retransmissionTimeouts a (tr ++ [Entry.user t .close]) y = retransmissionTimeouts a tr y := by
  rw [retransmissionTimeouts_snoc_other a tr y (.user t .close) (fun _ h => by cases h)
    (fun _ _ h => by cases h), earliestRtoPosition_snoc_close, hpos]
  simp

private theorem lastTextSendAt_snoc_close (tr : List (Entry Msg)) (t : Nat) :
    TcpLayerTopRowRecovery.lastTextSendAt (tr ++ [Entry.user t .close]) =
      TcpLayerTopRowRecovery.lastTextSendAt tr := by
  unfold TcpLayerTopRowRecovery.lastTextSendAt
  rw [proj_snoc_close_user, txs_snoc_closeRequested]

private theorem crossingAckSeen_snoc_closeRequested (p : List Event) (t : Nat) :
    crossingAckSeen (p ++ [Event.closeRequested t]) = crossingAckSeen p :=
  TcpProtoSpec.Progress.crossingAckSeen_snoc_other p _ rfl rfl

private theorem effProbeAny_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    TcpLayerTopRowReads.effProbeAny a (p ++ [Event.closeRequested t]) =
      TcpLayerTopRowReads.effProbeAny a p := by
  unfold TcpLayerTopRowReads.effProbeAny; rw [withPrefix_snoc, List.any_append]; simp

/-- What the state change of a live CLOSE keeps: the queued state is SYN-RECEIVED,
FIN-WAIT-1 or CLOSE-WAIT, with a four-tuple, and SYN-RECEIVED only from SYN-RECEIVED. -/
theorem finQueued_facts {st st' : conn.State}
    (sync : st = .SynReceived ∨ st = .Established ∨ st = .CloseWait)
    (state : st' = TcpLayerTopCloseSpec.finQueuedState st) :
    HasFourTuple st ∧ st ≠ .SynSent ∧ st ≠ .TimeWait ∧ st' ≠ .SynSent ∧ st' ≠ .TimeWait ∧
      (st' = .SynReceived → st = .SynReceived) := by
  subst state
  rcases sync with h | h | h <;> subst h <;>
    exact ⟨trivial, nofun, nofun, nofun, nofun, by simp [TcpLayerTopCloseSpec.finQueuedState]⟩

section

variable {Bf Rn : Type}

/-- **The deferred first-handoff record over a live CLOSE.** The call moves no
send position, hand-off mark, probe clock or timer, and the log gains a call that
moves neither the deferred origin nor `synAcked`. -/
private theorem deferredOrigin_snoc_close {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} (h : TcpLayerTopRowRecovery.DeferredOriginRowInv row inc)
    (sync : row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .CloseWait)
    (state : row'.state = TcpLayerTopCloseSpec.finQueuedState row.state)
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (smax : row'.send.max = row.send.max) (window : row'.send.window = row.send.window)
    (retrans : row'.retrans = row.retrans)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.user t .close]) :
    TcpLayerTopRowRecovery.DeferredOriginRowInv row' inc' := by
  obtain ⟨four0, _, _, _, _, _⟩ := finQueued_facts sync state
  have live : row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .TimeWait := by
    rcases sync with hs | hs | hs <;> rw [hs] <;> exact ⟨nofun, nofun, nofun⟩
  refine
    { unheld_deferred := fun _ _ _ idle armed hold0 => ?_
      flight_no_handoff := fun hfl => ?_
      non_live_no_handoff := fun hnl => ?_
      fin_acked_no_handoff := fun hfw => ?_
      syn_prefix_sync := ?_
      idle_probe_sync := fun _ idle held o ho => ?_
      idle_probe_far := h.idle_probe_far.of_same (fun _ => four0) una smax iss window
        (by rw [retrans]) (by rw [retrans]) }
  · rw [una, smax] at idle
    rw [retransmit] at armed
    rw [hold] at hold0
    rw [retrans]
    exact h.unheld_deferred live.1 live.2.1 live.2.2 idle armed hold0
  · rw [una, smax] at hfl
    rw [retrans]
    exact h.flight_no_handoff hfl
  · exfalso
    rw [state] at hnl
    rcases sync with hs | hs | hs <;> rw [hs] at hnl <;>
      simp [TcpLayerTopCloseSpec.finQueuedState] at hnl
  · exfalso
    rw [state] at hfw
    rcases sync with hs | hs | hs <;> rw [hs] at hfw <;>
      simp [TcpLayerTopCloseSpec.finQueuedState] at hfw
  · rw [agreed, log]
    intro pre hpre o ho
    rcases TcpLayerTopRowRecovery.prefix_snoc_cases hpre with hp | rfl
    · exact h.syn_prefix_sync pre hp o ho
    · rw [deferredRtoOrigin_snoc_close] at ho
      rw [proj_snoc_close_user, sndState_snoc_closeRequested]
      exact h.syn_prefix_sync _ (List.prefix_refl _) o ho
  · rw [agreed, log, deferredRtoOrigin_snoc_close] at ho
    rw [una, smax] at idle
    rw [retrans] at held
    rw [una, iss, window, retrans, retransmit]
    exact h.idle_probe_sync four0 idle held o ho

/-- **The recovery records over a live CLOSE.** -/
private theorem rowRecovery_snoc_close {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {t : Nat}
    (h : TcpLayerTopRowRecovery.RowRecovery row inc)
    (sync : row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .CloseWait)
    (state : row'.state = TcpLayerTopCloseSpec.finQueuedState row.state)
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (smax : row'.send.max = row.send.max)
    (congestion : row'.congestion = row.congestion) (retrans : row'.retrans = row.retrans)
    (limited : row'.send_cold.limited_sent = row.send_cold.limited_sent)
    (agreedRow : row'.agreed = row.agreed) (karn : row'.karn = row.karn) (rtt : row'.rtt = row.rtt)
    (lastSend : row'.incarnation.last_send = row.incarnation.last_send)
    (window : row'.send.window = row.send.window)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.user t .close])
    (finNone : row.send.fin = conn.Fin.None)
    (largest : row'.send_cold.largest_flight_segment = row.send_cold.largest_flight_segment)
    (resentEnd : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (fastGate : TcpLayerTopRowRecovery.FastGate row inc → TcpLayerTopRowRecovery.FastGate row' inc')
    (next : row'.send.next = row.send.next)
    (rxt : row'.send_cold.rxt = row.send_cold.rxt := by rr_keep)
    (resend : row'.incarnation.resend = row.incarnation.resend := by rr_keep)
    (roundCold : TcpLayerTopRowRecovery.RoundColdKept row row')
    (settings : row'.settings.reports = row.settings.reports := by rr_keep)
    (answered : row'.probe_answered = row.probe_answered := by rr_keep)
    (iwCount : TcpLayerTopRowIwCount.IwCount row inc → TcpLayerTopRowIwCount.IwCount row' inc')
    (ltCredit : TcpLayerTopRowIwCount.LtCredit row inc → TcpLayerTopRowIwCount.LtCredit row' inc') :
    TcpLayerTopRowRecovery.RowRecovery row' inc' := by
  obtain ⟨four0, _, _, ss', _, _⟩ := finQueued_facts sync state
  have four : HasFourTuple row'.state → HasFourTuple row.state := fun _ => four0
  have hproto : inc'.proto = inc.proto ++ [.closeRequested t] := by
    change proj (entries inc'.log) = proj (entries inc.log) ++ [.closeRequested t]
    rw [log, proj_snoc_close_user]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    TcpLayerTopRowRecovery.flightCover_of h.flight_cover four iss (Nat.le_of_eq (by rw [una]))
      (Nat.le_of_eq (by rw [smax])) (fun p hp => by rw [finNone] at hp; cases hp)
      (Nat.le_of_eq (by rw [largest])) agreed ⟨_, log⟩,
    h.resent_sync.of_same four iss una smax resentEnd (by rw [congestion]) (fun y => by
      rw [agreed, log, TcpLayerTopRowRecovery.timerResentPosition_snoc_other _ _ _ _
        (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h)])
      (fun _ => by rw [hproto, agreed, sndState_snoc_closeRequested]),
    TcpLayerTopRowRecovery.DupIdle.of_same h.dup_idle four una smax (Or.inl (by
      rw [agreed, log, dupAcks_snoc_close])), fastGate h.fast_gate,
    h.go_back.of_step_quiet (fun hf hlt _ => ⟨four hf, by rw [← next, ← smax]; exact hlt,
        Nat.le_of_eq (by rw [una]), Nat.le_of_eq (by rw [next])⟩) agreed _ log (by simp),
    h.go_back_pending.of_step (fun hf _ => ⟨four hf, Nat.le_of_eq (by rw [next]),
        Nat.le_of_eq (by rw [smax]), iss, Nat.le_of_eq (by rw [una])⟩) agreed _ log (by simp)
      (fun hs => by
        rw [hproto]
        simpa [ourSyns, txs, List.filterMap_append, Event.tx?] using hs),
    (h.rxt_high.of_step four una (Nat.le_of_eq (by rw [smax]))
      (fun p hp => by rw [finNone] at hp; cases hp) rxt).append_nosent agreed _ log (by simp),
    h.lost_owed.of_same four una smax resend (by rw [congestion]),
    TcpLayerTopRowRecovery.specRound_append_kept h.spec_round four
      (by rw [congestion]) (by rw [congestion]) una roundCold resend agreed log
      (fun he => by rwa [hproto, agreed, established_snoc_closeRequested] at he)
      (fun hep => by rwa [agreed, log, lossEpisode_snoc_close] at hep)
      (by simp),
    h.r1.append_calm four iss una smax next (by rw [congestion]) (by rw [congestion])
      (by rw [retrans]) (by rw [retrans]) settings
      (fun c => c.of_same four iss una smax (by rw [retrans]) window (by rw [retrans]) answered
        (by rw [retrans])) agreed log
      (TcpLayerTopRowRecovery.Calm.single
        (by rw [proj_snoc_close_user, sndState_snoc_closeRequested])
        (fun _ _ impossible => by cases impossible) (deferredRtoOrigin_snoc_close _ _ _)
        (fun y hy => ⟨by rw [earliestRtoPosition_snoc_close]; exact hy,
          ordinaryRtoStallSince_snoc_close _ _ _ _ hy⟩))
      (by simp) (by simp)
      (fun pa => by rw [hproto, agreed, probesAnswered_snoc_closeRequested] at pa; exact pa)
      (fun s => by rw [hproto, peerSyn_snoc_closeRequested]; exact s)
      (by rw [hproto]; simp [ourSyns, txs, List.filterMap_append, Event.tx?]), iwCount h.iw_count, ltCredit h.lt_credit⟩
  · intro hf hsyn
    rw [agreed, log, newRenoRecoveryEnd_snoc_close, una, smax, congestion]
    rw [iss, smax] at hsyn
    exact h.newreno_sync (four hf) hsyn
  · intro hf hest hep hdup
    rw [hproto, agreed, established_snoc_closeRequested] at hest
    rw [agreed, log, lossEpisode_snoc_close] at hep
    rw [agreed, log, dupAcks_snoc_close] at hdup
    rw [agreed, log, limitedSent_snoc_close, limited]
    exact h.limited_sync (four hf) hest hep hdup
  · intro hf hflight
    rw [una, smax] at hflight
    obtain ⟨hpos, hsince, hcount⟩ := h.retrans_origin_sync (four hf) hflight
    rw [agreed, log, una, retrans, earliestRtoPosition_snoc_close,
      ordinaryRtoStallSince_snoc_close _ _ _ _ hpos, retransmissionTimeouts_snoc_close _ _ _ _ hpos]
    exact ⟨hpos, hsince, hcount⟩
  · intro hf hsyn rp hrp
    rw [agreed, log, rtoRecoveryPoint_snoc_close] at hrp
    rw [una, smax, congestion]
    rw [iss, smax] at hsyn
    exact h.rto_sync (four hf) hsyn rp hrp
  · intro hf hidle
    rw [una, smax] at hidle
    obtain ⟨hdef, hnone⟩ := h.handoff_sync (four hf) hidle
    rw [retrans, agreed, log, deferredRtoOrigin_snoc_close, una]
    refine ⟨fun held => ?_, hnone⟩
    obtain ⟨o, ho, hseq, htime, hpos, hcount⟩ := hdef held
    rw [earliestRtoPosition_snoc_close, retransmissionTimeouts_snoc_close _ _ _ _ hpos]
    exact ⟨o, ho, hseq, htime, hpos, hcount⟩
  · intro hst
    exact absurd hst ss'
  · exact TcpLayerTopRowRecovery.karnUnsampled_snoc h.karn_unsampled four (by rw [agreedRow]) karn
      una smax agreed log (fun _ _ hs => by cases hs)
  · exact TcpLayerTopRowRecovery.rtoEst_of_same h.rto_est_sync four rtt
      (by rw [agreed, log, rtoAfter_snoc_close])
  · exact TcpLayerTopRowRecovery.lastSendLe_of_same h.last_send_sync four lastSend
      (by rw [log, lastTextSendAt_snoc_close])
  · exact fun _ => deferredOrigin_snoc_close (h.deferred_origin four0) sync state iss una smax
      window retrans retransmit hold agreed log
  · exact h.una_since_far.of_same four una smax (by rw [retrans]) (by rw [retrans]) retransmit

/-- **The row reads over a live CLOSE.** ESTABLISHED becomes FIN-WAIT-1; every read is
gated on a four-tuple, TIME-WAIT, SYN-SENT or SYN-RECEIVED, and the queued state stays
in the same class. -/
private theorem rowReads_snoc_close {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {t : Nat}
    (old : TcpLayerTopRowReads.RowReads row inc)
    (sync : row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .CloseWait)
    (state : row'.state = TcpLayerTopCloseSpec.finQueuedState row.state)
    (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = row.probes_unanswered)
    (agreedRow : row'.agreed = row.agreed) (ecn : row'.ecn = row.ecn)
    (retrans : row'.retrans = row.retrans)
    (clock : row.now.val ≤ row'.now.val) (challenge : row'.challenge = row.challenge)
    (answered : row'.probe_answered = row.probe_answered)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.user t .close])
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (smax : row'.send.max = row.send.max)
    (next : row'.recv.next = row.recv.next) (edge : row'.recv.edge = row.recv.edge)
    (recvIrs : row'.recv.irs = row.recv.irs) (fromTw : row'.reopen.from_tw = row.reopen.from_tw)
    (recvFin : row'.recv.fin = row.recv.fin) (ackTimer : row'.timers.ack = row.timers.ack)
    (ackOwed : row'.ack_owed = row.ack_owed)
    (lastAck : row'.last_ack_sent = row.last_ack_sent)
    (offer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (tsBytes : row'.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (tsBytesAt : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (estUna : row.state = .Established → row.send.una ≠ row.send.iss)
    (isnEq : row'.isn = row.isn)
    (rtTimer : row'.timers.retransmit = row.timers.retransmit)
    (rto : row'.rtt.rto = row.rtt.rto)
    (congestion : row'.congestion = row.congestion)
    (sendCold : row'.send_cold = row.send_cold)
    (sendNext : row'.send.next = row.send.next)
    (earlyFin : row'.recv_cold.early_fin = row.recv_cold.early_fin)
    (estFin : row.state = .Established → row.recv.fin = false)
    (finNone : row.send.fin = conn.Fin.None)
    (finQ : row'.send.fin = conn.Fin.Queued)
    (openedEq : row'.opened = row.opened)
    (persistTimer : row'.timers.persist = row.timers.persist)
    (resend : row'.incarnation.resend = row.incarnation.resend) :
    TcpLayerTopRowReads.RowReads row' inc' := by
  obtain ⟨four0, ss0, tw0, ss', -, sr'⟩ := finQueued_facts sync state
  have hproto : inc'.proto = inc.proto ++ [.closeRequested t] := by
    change proj (entries inc'.log) = proj (entries inc.log) ++ [.closeRequested t]
    rw [log, proj_snoc_close_user]
  have hst : row'.state ∈ [.SynReceived, .FinWait1, .CloseWait] := by
    rw [state]
    rcases sync with h | h | h <;> rw [h] <;> simp [TcpLayerTopCloseSpec.finQueuedState]
  refine TcpLayerTopRowReads.RowReads.of_states [.SynReceived, .FinWait1, .CloseWait] hst ?_
  states_rest
  case ka_off_probes =>
    intro _ off
    rw [ka] at off
    rw [probes]
    exact old.ka_off_probes four0 off
  case ecn_off_quiet =>
    intro _ off
    rw [agreedRow] at off
    rw [ecn]
    exact old.ecn_off_quiet four0 off
  case ecn_may_mark =>
    intro _ _ ready on
    rw [agreedRow] at on
    rw [hproto, ecnMayMark_snoc_closeRequested]
    refine old.ecn_may_mark four0 ss0 (fun syn => ?_) on
    have after : row'.state = .SynReceived := by rw [state, syn]; rfl
    have sent := ready after
    rw [iss, smax] at sent
    exact sent
  case challenge_sync =>
    intro _
    obtain ⟨window, count⟩ := old.challenge_sync four0
    rw [challenge, agreed, log]
    exact ⟨Nat.le_trans window clock, fun rb key =>
      Nat.le_trans (count rb key)
        (TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ [.user t .close] _)⟩
  case probe_sync =>
    intro _
    have hp : (row.retrans.probe_seen = true ↔
        TcpLayerTopRowReads.effProbeAny inc.agreed inc.proto = true) ∧
        (row.probe_answered = conn.Answered.Yes → row.retrans.probe_seen = true) :=
      old.probe_sync four0
    show (row'.retrans.probe_seen = true ↔
        TcpLayerTopRowReads.effProbeAny inc'.agreed inc'.proto = true) ∧
      (row'.probe_answered = conn.Answered.Yes → row'.retrans.probe_seen = true)
    rw [retrans, answered, hproto, agreed, effProbeAny_snoc_closeRequested]
    exact hp
  case crossing_taken =>
    intro st sent ne
    rw [hproto, ourSyns_snoc_closeRequested] at sent
    rw [hproto, peerSyns_snoc_closeRequested]
    exact old.crossing_taken (sr' st) sent (marker ▸ ne)
  case crossing_awaited =>
    intro st act aw
    rw [hproto, passiveOpen_snoc_closeRequested] at act
    rw [hproto, peerSyns_snoc_closeRequested, crossingAckSeen_snoc_closeRequested]
    exact old.crossing_awaited (sr' st) act (marker ▸ aw)
  case unsent_wnd =>
    intro st hmax
    rw [iss, smax] at hmax
    rw [next, edge]
    exact old.unsent_wnd (sr' st) hmax
  case unsent_crossing =>
    intro st hmax
    rw [iss, smax] at hmax
    rw [marker]
    exact old.unsent_crossing (sr' st) hmax
  case awaited_syns =>
    intro st act aw
    rw [hproto, passiveOpen_snoc_closeRequested] at act
    obtain ⟨peer, ours⟩ := old.awaited_syns (sr' st) act (marker ▸ aw)
    rw [hproto]
    exact ⟨TcpLayerTopRowReads.peerSynIrs_of_same peer recvIrs (rxs_snoc_closeRequested _ _),
      TcpLayerTopRowReads.ourSynIss_of_same ours iss smax (txs_snoc_closeRequested _ _)⟩
  case reopened_settled =>
    intro st ftw
    rw [marker]
    exact old.reopened_settled (sr' st) (fromTw ▸ ftw)
  case fin_ack_owed =>
    exact TcpLayerTopRowReads.finAckOwed_of_mono old.fin_ack_owed four0 tw0 recvFin ackTimer
      (fun h => by rw [ackOwed]; exact h)
  case awaited_fresh =>
    intro st act aw off on
    rw [hproto, passiveOpen_snoc_closeRequested] at act
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := old.awaited_fresh (sr' st) act (marker ▸ aw)
      (by rw [← agreedRow]; exact off) (by rw [← offer]; exact on)
    rw [hproto]
    refine ⟨by rw [lastAck, next]; exact h1, by rw [next, recvIrs]; exact h2,
      fun t0 => by unfold bytesSent; rw [txs_snoc_closeRequested]; exact h3 t0,
      by rw [tsBytes]; exact h4, by rw [tsBytesAt]; omega,
      by rw [agreed, tsState_snoc_closeRequested]; exact h6,
      by rw [ourSyns_snoc_closeRequested]; exact h7⟩
  case synrecv_max =>
    intro st
    rw [iss, smax]
    exact old.synrecv_max (sr' st)
  case awaited_open =>
    intro st aw
    obtain ⟨hlog, hsh⟩ := old.awaited_open (sr' st) (marker ▸ aw)
    rw [hproto]
    refine ⟨TcpLayerTopRowReads.awaitedLogOk_of_eq (rxs_snoc_closeRequested _ _)
      (txs_snoc_closeRequested _ _) hlog, fun off => ?_⟩
    rw [agreedRow] at off ⊢
    exact hsh off
  case awaited_quiet =>
    intro st
    exact TcpLayerTopRowReads.awaitedQuiet_of_same old.awaited_quiet
      (st.trans (sr' st).symm) marker (by rw [hproto, passiveOpen_snoc_closeRequested])
      (congrArg (·.ece_owed) ecn) (by rw [hproto, ectEver_snoc_closeRequested]) st
  case syn_unseen =>
    intro _ _ huna
    rw [una, iss] at huna
    rw [retrans]
    exact old.syn_unseen tw0 four0 huna
  case synack_head =>
    intro _ _
    unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
    rw [agreed, hproto]
    exact TcpLayerTopRowSynUnacked.head_append_noRx inc.proto [.closeRequested t]
      (by simp [Event.rx?]) (old.synack_head four0 tw0)
  case shift_off =>
    intro _ _ off
    rw [agreedRow] at off ⊢
    exact old.shift_off four0 ss0 off
  case synack_ack =>
    intro st hu hm
    rw [agreed, hproto] at hm
    have hm0 := TcpLayerTopRowSynUnacked.mem_snoc_noRx (e := Event.closeRequested t) rfl hm
    rw [una, iss] at hu
    rw [smax, iss, ackOwed]
    rcases sync with h | h | h
    · exact old.synack_ack (Or.inl h) hu hm0
    · exact absurd hu (estUna h)
    · exfalso
      rw [state, h] at st
      rcases st with e | e | e <;> simp [TcpLayerTopCloseSpec.finQueuedState] at e
  case seat_reads =>
    intro st hmax due
    rw [ecn, retrans]
    rw [smax, iss] at hmax
    rcases sync with h | h | h
    · obtain ⟨s1, s2, s3, s4, s5⟩ := old.seat_reads (Or.inr h) hmax (by rwa [isnEq] at due)
      exact ⟨s1, s2, s3, by rw [agreed, log, lastReductionOffset_snoc_close]; exact s4,
        by rw [congestion]; exact s5⟩
    · exfalso
      rw [state, h] at st
      rcases st with e | e <;> simp [TcpLayerTopCloseSpec.finQueuedState] at e
    · exfalso
      rw [state, h] at st
      rcases st with e | e <;> simp [TcpLayerTopCloseSpec.finQueuedState] at e
  case syn_recv_fresh =>
    intro st
    exact TcpLayerTopRowReads.synRecvFresh_of_kept old.syn_recv_fresh (st.trans (sr' st).symm)
      congestion agreedRow (by rw [sendCold]) earlyFin iss smax isnEq st
  case rto_armed =>
    intro _ hold lt
    rw [ecn] at hold
    rw [una, smax] at lt
    exact TcpLayerTopRowReads.rtoDisj_of_same rtTimer rto clock (old.rto_armed four0 hold lt)
  case syn_recv_lost =>
    intro st
    exact TcpLayerTopRowReads.synRecvLost_of_log old.syn_recv_lost (st.trans (sr' st).symm)
      (by rw [congestion]) (by rw [congestion]) sendNext iss smax
      (by rw [hproto, ourSyns_snoc_closeRequested]) (by rw [hproto, rxs_snoc_closeRequested]) st
  case fw1_syn_cong =>
    -- CLOSE in SYN-RECEIVED keeps the congestion state: the FIN-WAIT-1 row reads
    -- `syn_recv_fresh` and `syn_recv_lost` of the SYN-RECEIVED row
    intro st hu
    rcases sync with h | h | h
    · exact TcpLayerTopRowReads.fw1SynCong_of_synRecv old.syn_recv_fresh old.syn_recv_lost h
        congestion (by rw [agreedRow]) (by rw [sendCold]) sendNext iss
        (by rw [hproto, ourSyns_snoc_closeRequested]) (by rw [hproto, rxs_snoc_closeRequested]) st hu
    · exact absurd (show row.send.una = row.send.iss by rw [← una, ← iss]; exact hu) (estUna h)
    · exfalso
      rw [state, h] at st
      simp [TcpLayerTopCloseSpec.finQueuedState] at st
  case recv_fin_state =>
    -- CLOSE keeps CLOSE-WAIT with the peer's FIN taken; it moves ESTABLISHED, which has
    -- not taken it, to FIN-WAIT-1
    constructor
    · intro st
      rw [recvFin]
      rw [state] at st
      rcases sync with h | h | h
      · rw [h] at st
        simp [TcpLayerTopCloseSpec.finQueuedState] at st
      · rw [h] at st
        simp [TcpLayerTopCloseSpec.finQueuedState] at st
      · exact old.recv_fin_state.1 h
    · intro st
      rw [recvFin]
      rw [state] at st
      rcases sync with h | h | h
      · rw [h] at st
        simp [TcpLayerTopCloseSpec.finQueuedState] at st
      · exact estFin h
      · rw [h] at st
        simp [TcpLayerTopCloseSpec.finQueuedState] at st
  case fin_past_iss =>
    -- CLOSE queues the FIN: none is sent
    exact TcpLayerTopRowReads.finPastIss_of_not_sent (fun at' h => by rw [finQ] at h; cases h)
  case fast_una_le =>
    -- CLOSE keeps the congestion state and SND.UNA
    intro _ fast
    rw [congestion] at fast
    rw [una, congestion]
    exact old.fast_una_le four0 fast
  case cwnd_le_largest =>
    -- CLOSE keeps the congestion state
    intro _
    rw [congestion]
    exact old.cwnd_le_largest four0
  case iss_guard =>
    -- CLOSE keeps SND.UNA, ISS, SND.MAX, the congestion and ECN state; the queued FIN keeps
    -- the data end at SND.MAX, as the unsent FIN before it
    intro st hu
    rw [una, iss] at hu
    have st0 : row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
        row.state = .Closing := by
      rcases sync with h | h | h
      · exact Or.inr (Or.inl h)
      · exact absurd hu (estUna h)
      · rw [state, h] at st
        simp [TcpLayerTopCloseSpec.finQueuedState] at st
    obtain ⟨h1, h2, h2w⟩ := old.iss_guard st0 hu
    refine ⟨by rw [ecn]; exact h1, fun hc => ?_, fun hm hc => ?_⟩
    · rw [congestion] at hc
      have h3 := h2 hc
      rw [TcpLayerTier1.eceDataEnd_of_fin_none finNone] at h3
      rw [ecn, TcpLayerTier1.eceDataEnd_of_fin_queued finQ, smax]
      exact h3
    · rw [congestion] at hc
      rw [ecn, iss]
      exact h2w (by rw [← smax, ← iss]; exact hm) hc
  case isn_due_passive =>
    -- CLOSE keeps ISS, SND.MAX, the ISS choice and how the row was opened
    intro st hmax due
    rw [smax, iss] at hmax
    rw [isnEq] at due
    rw [openedEq, fromTw]
    exact old.isn_due_passive (sr' st) hmax due
  case mss_pos =>
    -- CLOSE keeps the state's four-tuple and the congestion state
    intro four
    rw [congestion]
    exact old.mss_pos four0
  case fast_recover_lt_ru =>
    -- CLOSE keeps the agreement, the congestion state and the ECN state
    intro _ on fast
    rw [agreedRow] at on
    rw [congestion] at fast
    rw [congestion, ecn]
    exact old.fast_recover_lt_ru four0 on fast
  case syn_recv_unheld =>
    -- CLOSE keeps the ECN hold
    intro st
    rw [ecn]
    exact old.syn_recv_unheld (sr' st)
  case syn_timers_quiet =>
    -- CLOSE keeps the delayed-ACK and persist deadlines and the probes
    rintro (st | st)
    · exact absurd st ss'
    · rw [ackTimer, persistTimer, probes]; exact old.syn_timers_quiet (Or.inr (sr' st))
  case timer_resend_cursor =>
    -- CLOSE keeps the congestion state, the send sequence, the resend owed and `send_cold`
    exact TcpLayerTopRowReads.timeoutResendCursor_of_kept old.timer_resend_cursor (fun _ => four0)
      (by rw [congestion]) una sendNext smax resend (by rw [sendCold])
  case cwnd_floor =>
    -- CLOSE keeps the congestion state, SND.UNA and the probe position
    exact TcpLayerTopRowReads.cwndFloor_of_kept old.cwnd_floor (fun _ => four0) (by rw [congestion])
      (by rw [congestion]) (by rw [congestion]) (by rw [congestion]) una iss (by rw [retrans])
  case first_syn_ack =>
    -- CLOSE keeps the send sequence and `send_cold`, and appends a call that owes nothing
    intro _
    obtain ⟨hA, hB⟩ := old.first_syn_ack four0
    refine ⟨fun sus hu hlt hm => ?_, fun ho => ?_⟩
    · rw [sendCold]
      rw [una, iss] at hu
      rw [smax, iss] at hlt
      rw [agreed, hproto] at hm
      have hm0 := TcpLayerTopRowSynUnacked.mem_snoc_noRx (e := Event.closeRequested t) rfl hm
      rcases sync with h | h | h
      · exact hA (Or.inl h) hu hlt hm0
      · exact absurd hu (estUna h)
      · exfalso
        rw [state, h] at sus
        rcases sus with e | e | e <;> simp [TcpLayerTopCloseSpec.finQueuedState] at e
    · rw [sendCold] at ho
      refine ⟨ss', fun sus hu => ?_⟩
      rw [una, iss] at hu
      rw [hproto, ourSyns_snoc_closeRequested]
      rcases sync with h | h | h
      · exact (hB ho).2 (Or.inl h) hu
      · exact absurd hu (estUna h)
      · exfalso
        rw [state, h] at sus
        rcases sus with e | e | e <;> simp [TcpLayerTopCloseSpec.finQueuedState] at e

/-- A Limited Transmit send the log allows is still allowed after a CLOSE call: the call is no
arrival, no send and no timeout, and our and the peer's SYNs are kept. -/
private theorem ltLogKept_snoc_close {inc inc' : Inc Msg} {t : Nat}
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [.user t .close]) :
    TcpLayerTopRowIwCount.LtLogKept inc inc' := by
  intro e
  change established inc'.agreed (proj (entries inc'.log)) = true at e
  rw [agreed, log, proj_snoc_close_user, established_snoc_closeRequested] at e
  refine ⟨e, fun hl => ?_⟩
  rw [agreed, log]
  have hr : inRecovery inc.agreed (entries inc.log ++ [.user t .close]) =
      inRecovery inc.agreed (entries inc.log) := by
    unfold inRecovery
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hd : dupAcks inc.agreed (entries inc.log ++ [.user t .close]) = dupAcks inc.agreed (entries inc.log) := by
    unfold dupAcks
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hn : newSackInfo inc.agreed (entries inc.log ++ [.user t .close]) =
      newSackInfo inc.agreed (entries inc.log) :=
    TcpLayerTopRowRecovery.newSackInfo_snoc_not_received _ _ _ (fun _ _ h => by cases h)
  have hs : sackAgreed (proj (entries inc.log ++ [.user t .close])) = sackAgreed (proj (entries inc.log)) := by
    rw [proj_snoc_close_user]; unfold sackAgreed
    rw [ourSyns_snoc_closeRequested, peerSyn_snoc_closeRequested]
  unfold limitedTransmitAllowed at hl ⊢
  simp only at hl ⊢
  rw [hr, hd, hs, hn]; exact hl

/-- **The row records over a live CLOSE** (`call_close` in SYN-RECEIVED, ESTABLISHED or
CLOSE-WAIT): the row queues its FIN, keeps every field the records read, and its log
gains the call. -/
theorem rowRecords_snoc_close
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {t : Nat}
    (h : TcpLayerTopRowsInvPlus.RowRecords lwE row inc)
    (sync : row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .CloseWait)
    (state : row'.state = TcpLayerTopCloseSpec.finQueuedState row.state)
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (smax : row'.send.max = row.send.max)
    (congestion : row'.congestion = row.congestion) (retrans : row'.retrans = row.retrans)
    (sendCold : row'.send_cold = row.send_cold)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (agreedRow : row'.agreed = row.agreed) (ends : row'.ends = row.ends)
    (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = row.probes_unanswered)
    (ecn : row'.ecn = row.ecn) (clock : row.now.val ≤ row'.now.val)
    (challenge : row'.challenge = row.challenge)
    (answered : row'.probe_answered = row.probe_answered)
    (karn : row'.karn = row.karn) (rtt : row'.rtt = row.rtt)
    (lastSend : row'.incarnation.last_send = row.incarnation.last_send)
    (sacked : row'.sacked = row.sacked)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.user t .close])
    (next : row'.recv.next = row.recv.next) (edge : row'.recv.edge = row.recv.edge)
    (recvIrs : row'.recv.irs = row.recv.irs) (fromTw : row'.reopen.from_tw = row.reopen.from_tw)
    (recvFin : row'.recv.fin = row.recv.fin) (ackTimer : row'.timers.ack = row.timers.ack)
    (ackOwed : row'.ack_owed = row.ack_owed)
    (lastAck : row'.last_ack_sent = row.last_ack_sent)
    (offer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (tsBytes : row'.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (tsBytesAt : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (window : row'.send.window = row.send.window)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (estUna : row.state = .Established → row.send.una ≠ row.send.iss)
    (isnEq : row'.isn = row.isn)
    (rtTimer : row'.timers.retransmit = row.timers.retransmit)
    (finNone : row.send.fin = conn.Fin.None)
    (sendNext : row'.send.next = row.send.next)
    (earlyFin : row'.recv_cold.early_fin = row.recv_cold.early_fin)
    (estFin : row.state = .Established → row.recv.fin = false)
    (finQ : row'.send.fin = conn.Fin.Queued)
    (openedEq : row'.opened = row.opened)
    (persistTimer : row'.timers.persist = row.timers.persist)
    (sendLen : row'.send_buffer.len = row.send_buffer.len)
    (keepIwBit : row.send.una.val = row.send.iss.val + 1 →
      row.send.max.val < textStart row + row.send_buffer.len.val →
      (row.cold_mask.val &&& conn.COLD_IW.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_IW.val) ≠ 0)
    (resend : row'.incarnation.resend = row.incarnation.resend := by rfl)
    (settings : row'.settings.reports = row.settings.reports := by rr_keep)
    (limitedBit : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h) :
    TcpLayerTopRowsInvPlus.RowRecords lwE row' inc' := by
  obtain ⟨recovery, reads, path, sack⟩ := h
  obtain ⟨four0, _, tw0, _, _, _⟩ := finQueued_facts sync state
  have iwCount : TcpLayerTopRowIwCount.IwCount row inc → TcpLayerTopRowIwCount.IwCount row' inc' := by
    intro prior _ _ est dataAcked entered queued
    have beforeEst : established inc.agreed inc.proto = true := by
      change established inc'.agreed (proj (entries inc'.log)) = true at est
      rwa [agreed, log, proj_snoc_close_user, established_snoc_closeRequested] at est
    have beforeData : firstDataAcked inc.agreed inc.proto = false := by
      change firstDataAcked inc'.agreed (proj (entries inc'.log)) = false at dataAcked
      rw [agreed, log] at dataAcked
      exact TcpLayerTopRowRecovery.firstDataAcked_snoc_false _ _ _ dataAcked
    have beforeEntered : recoveryEntered inc.agreed (entries inc.log) = false := by
      rw [agreed, log] at entered
      exact TcpLayerTopRowRecovery.recoveryEntered_false_of_append _ _ _ entered
    have countEq : TcpLayerTopRowIwCount.iwSends inc'.agreed (entries inc'.log) =
        TcpLayerTopRowIwCount.iwSends inc.agreed (entries inc.log) := by
      rw [agreed, log, TcpLayerTopRowIwCount.iwSends_snoc_not_sent]
      intro _ _ impossible
      cases impossible
    have sameLost : synLost inc'.proto = synLost inc.proto := by
      change synLost (proj (entries inc'.log)) = synLost inc.proto
      rw [log, proj_snoc_close_user]
      exact TcpLayerTopRowReads.synLost_congr (ourSyns_snoc_closeRequested _ _) (rxs_snoc_closeRequested _ _)
    have pending := queued.resolve_left (by rw [finQ]; nofun)
    unfold textStart at pending
    rw [una, iss, smax, sendLen] at pending
    obtain ⟨bit, oldUna, count, lost⟩ := prior four0 tw0 beforeEst beforeData beforeEntered (Or.inl finNone)
    refine ⟨keepIwBit oldUna pending bit, by rw [una, iss]; exact oldUna, ?_, fun hs => ?_⟩
    · rw [countEq, sendCold]
      exact count
    · rw [congestion]
      exact lost (by rwa [sameLost] at hs)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rowRecovery_snoc_close recovery sync state iss una smax congestion retrans
      (by rw [sendCold]) agreedRow karn rtt lastSend window retransmit (by rw [ecn]) agreed log finNone (by rw [sendCold])
      (by rw [sendCold])
      (fun o => TcpLayerTopRowRecovery.FastGate.snoc_same o (fun _ => four0)
        ⟨fun e => absurd e (finQueued_facts sync state).2.2.2.1,
          fun e => absurd e (finQueued_facts sync state).2.1⟩
        sendNext smax (by rw [congestion]) (by rw [congestion]) (by rw [congestion])
        (by rw [agreedRow]) resend (by rw [sendCold]) (by rw [sendCold]) (by rw [sendCold])
        (by rw [sendCold]) agreed log (lossEpisode_snoc_close _ _ _) (fun _ _ h => by cases h)
        (fun he => by
          change established inc'.agreed (proj (entries inc'.log)) = true at he
          rw [agreed, log, proj_snoc_close_user, established_snoc_closeRequested] at he
          exact he) limitedBit) sendNext (by rw [sendCold]) resend
      (by unfold TcpLayerTopRowRecovery.RoundColdKept; rw [sendCold]; simp) settings answered iwCount
      (fun lt => TcpLayerTopRowIwCount.LtCredit.of_same lt (fun _ => four0) (by rw [sendCold])
        (ltLogKept_snoc_close agreed log)
        (fun _ => by rcases sync with st | st | st <;> rw [st] <;> nofun))
  · exact rowReads_snoc_close reads sync state ka probes agreedRow ecn retrans clock challenge
      answered marker agreed log iss una smax next edge recvIrs fromTw recvFin ackTimer ackOwed
      lastAck offer tsBytes tsBytesAt estUna isnEq rtTimer (by rw [rtt]) congestion sendCold sendNext earlyFin
      estFin finNone finQ openedEq persistTimer resend
  · exact path.of_append (fun _ _ => ⟨four0, tw0⟩) (by rw [ends]) (by rw [sendCold])
      (by rw [congestion]) (by rw [agreedRow]) log
      (fun e he _ _ => by
        rw [List.mem_singleton] at he
        subst he
        exact ⟨nofun, nofun⟩)
  · exact sack.of_append (fun _ => four0) (by rw [sacked]) agreed log
      (fun e he _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
      (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
      una (by rw [smax]) (by rw [sacked])
      (TcpLayerTopRowSack.FirstOwed.frame (es := [.user t .close]) sack.first_owed (fun _ => four0)
        (fun h => resend.symm.trans h)
        (by rw [congestion]) una (fun h => by rw [smax] at h; exact h)
        (fun _ => by rw [sendNext]) (by rw [sendCold]) sacked (by rw [congestion]) agreed log
        (fun e he => by rw [List.mem_singleton] at he; subst he; exact
          ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h),
            (fun _ _ h => by cases h)⟩)
        (by rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user,
          TcpLayerTopCloseUserRfc.sndState_snoc_closeRequested]))

end

end TcpLayerTopCloseCall
