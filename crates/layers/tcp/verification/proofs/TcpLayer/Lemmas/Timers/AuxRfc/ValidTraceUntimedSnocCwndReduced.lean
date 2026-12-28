import TcpProtoSpec.Endpoint
import TcpProtoSpec.Progress
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpProtoSpec.WireRoundTrip
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Timers.ExpiryInTime

open TcpProtoSpec
open TcpLayerTopHandshakeReclaim (withPrefix_snoc timesOk_snoc agreedOk_of_validTraceUntimed)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersAuxRfc

/-! # Phase 4 pure-RFC auxiliary-entry snoc lemmas (`TcpLayerTopTimersAuxRfc`)

Single-step `ValidTraceUntimed`, `EndpointTraceUntimed`, and
`NoPendingEndpointObligations` preservation for timer and handoff entries:

* `Entry.timerExpired t` (non-closing timeout / ECN timer hold release)
* `Entry.negativeAdvice t` (R1 negative advice)
* `Entry.report t .excessiveRetransmission` (R1 application report)
* `Entry.congestion t c` (RTO backoff / idle restart cwnd record)
* `Entry.wire (.cwndReduced t)` (ECN cwnd reduction record)
* `Entry.lowerDeferred t y syn` (the first segment's deferred handoff)

Uses the clean `NotInRxOrLossReaction` barrier predicate so reaction entries
(`.report`, `.congestion`, `.wire (.cwndReduced _)`) chained after `.timerExpired`,
`.negativeAdvice`, or `.sent` compose sequentially with zero burst explosion.
-/

/-! ## 1. `ValidTraceUntimed` preservation for `p ++ [.cwndReduced t]` -/

theorem rxs_snoc_cwndReduced (p : List Event) (t : Nat) :
    rxs (p ++ [.cwndReduced t]) = rxs p := by
  simp [rxs, List.filterMap_append, Event.rx?]

theorem txs_snoc_cwndReduced (p : List Event) (t : Nat) :
    txs (p ++ [.cwndReduced t]) = txs p := by
  simp [txs, List.filterMap_append, Event.tx?]

theorem sndState_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    sndState a (p ++ [.cwndReduced t]) = sndState a p := by
  unfold sndState; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

theorem bytesSent_snoc_cwndReduced (p : List Event) (t t0 : Nat) :
    bytesSent (p ++ [.cwndReduced t]) t0 = bytesSent p t0 := by
  simp [bytesSent, txs_snoc_cwndReduced]

theorem ourSyns_snoc_cwndReduced (p : List Event) (t : Nat) :
    ourSyns (p ++ [.cwndReduced t]) = ourSyns p := by
  unfold ourSyns; rw [txs_snoc_cwndReduced]

theorem acksSpent_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    acksSpent a (p ++ [.cwndReduced t]) = acksSpent a p := by
  unfold acksSpent; rw [withPrefix_snoc, List.filter_append, List.filter_cons, List.filter_nil]; simp

theorem agreedOk_snoc_cwndReduced (v : IpVersion) (r : Nat) (p : List Event) (t : Nat) (a : Agreed)
    (h : AgreedOk v r p a) : AgreedOk v r (p ++ [.cwndReduced t]) a := by
  have hps : peerSyn (p ++ [.cwndReduced t]) = peerSyn p := by
    unfold peerSyn; rw [rxs_snoc_cwndReduced]
  have hpss : peerSyns (p ++ [.cwndReduced t]) = peerSyns p := by
    unfold peerSyns; rw [rxs_snoc_cwndReduced, withPrefix_snoc]
    have hfs : ∀ (f : List Event × Event → Option Segment), f (p, Event.cwndReduced t) = none →
        (withPrefix p ++ [(p, Event.cwndReduced t)]).findSome? f = (withPrefix p).findSome? f :=
      fun f hf => by rw [List.findSome?_append]; cases (withPrefix p).findSome? f <;> simp [hf]
    dsimp only; rw [hfs _ rfl]
  have hos : ourSyns (p ++ [.cwndReduced t]) = ourSyns p := ourSyns_snoc_cwndReduced p t
  have hhs : handshakeSeen (p ++ [.cwndReduced t]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hcs : crossingSyns (p ++ [.cwndReduced t]) = crossingSyns p := by
    unfold crossingSyns; rw [hos, rxs_snoc_cwndReduced]
  have hws : windowScaleSeen (p ++ [.cwndReduced t]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hos]
  have hcas : crossingAckSeen (p ++ [.cwndReduced t]) = crossingAckSeen p :=
    TcpProtoSpec.Progress.crossingAckSeen_snoc_other p _ rfl rfl
  have hcos : crossingOptionsSettled (p ++ [.cwndReduced t]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [hcas, hos, hpss]
  unfold AgreedOk at h ⊢
  rw [hps, hhs, hpss, hos, hcs, hws, hcos]
  exact h

theorem validTraceUntimed_snoc_cwndReduced {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (t : Nat)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hnpa : pendingAbort a p = false)
    (hnla : ¬ (lastAck a p = true ∧ ourFinAcked a p = true))
    (hntw : ¬ (timeWait a p = true ∧ twAnchor a p + 2 * mslMs ≤ t)) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.cwndReduced t]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, timesOk_snoc p (.cwndReduced t) hTimes ht, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    rw [List.filterMap_append]
    simpa using hPorts
  · intro cap hc; rw [sndState_snoc_cwndReduced]; exact hCap cap hc
  · intro hag hany; rw [txs_snoc_cwndReduced] at hany
    have h1 := hTsClk hag hany
    have hfn : bytesSent (p ++ [.cwndReduced t]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_cwndReduced p t t0
    rw [hfn]; exact h1
  · intro hne_syn; rw [ourSyns_snoc_cwndReduced] at hne_syn; exact hIsn hne_syn
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [List.take_append_of_le_length hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.cwndReduced t]).take n = p ++ [Event.cwndReduced t] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_cwndReduced, rxs_snoc_cwndReduced]
        have := hAckCnt.1 p.length; rwa [List.take_length] at this
    · intro pe hpe
      rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · trivial
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · exact ⟨agreedOk_snoc_cwndReduced _ _ p t a hAg, hne,
        fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpa]),
        fun h1 h2 => False.elim (hnla ⟨h1, h2⟩),
        fun h1 h2 => False.elim (hntw ⟨h1, h2⟩),
        trivial⟩

/-! ## 2. `NotInRxOrLossReaction` barrier predicate -/

/-- Every `.received` and `.lossDetected` entry in `tr` already has its contiguous
reaction burst closed strictly before `tr.length` (so appending ANY entry — even a
reaction entry — leaves `reactionEnd` and `rtoAtReaction` at every `.received` /
`.lossDetected` index unchanged). -/
def NotInRxOrLossReaction {M : Type} (tr : List (Entry M)) : Prop :=
  ∀ j, j < tr.length →
    ((∃ r m, tr[j]? = some (.received r m)) ∨ (∃ t y, tr[j]? = some (.lossDetected t y))) →
    reactionEnd tr j < tr.length

theorem reactionEnd_snoc_of_lt {M : Type} (tr : List (Entry M)) (e : Entry M) {j : Nat}
    (hlt : reactionEnd tr j < tr.length) :
    reactionEnd (tr ++ [e]) j = reactionEnd tr j := by
  have hj : j < tr.length := by
    have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
    omega
  unfold reactionEnd at hlt ⊢; dsimp only at hlt ⊢
  rw [List.drop_append_of_le_length hj]
  have htw : ∀ (xs : List (Entry M)), (xs.takeWhile Entry.isReaction).length < xs.length →
      (xs ++ [e]).takeWhile Entry.isReaction = xs.takeWhile Entry.isReaction := by
    intro xs hlt'; induction xs with
    | nil => simp at hlt'
    | cons x xs ih =>
      simp only [List.cons_append, List.takeWhile]
      cases hx : x.isReaction
      · rfl
      · simp only [List.takeWhile, hx, List.length_cons] at hlt'
        simp [ih (by omega)]
  have hlt_drop : ((tr.drop (j + 1)).takeWhile Entry.isReaction).length < (tr.drop (j + 1)).length := by
    simp only [List.length_drop]; omega
  rw [htw (tr.drop (j + 1)) hlt_drop]

theorem rtoAtReaction_snoc_of_lt {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M) {j : Nat}
    (hlt : reactionEnd tr j < tr.length) :
    rtoAtReaction p a (tr ++ [e]) j = rtoAtReaction p a tr j := by
  unfold rtoAtReaction
  rw [reactionEnd_snoc_of_lt tr e hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]

/-- Appending any non-reaction, non-received, non-lossDetected entry (such as
`.timerExpired t`, `.negativeAdvice t`, or `.sent x m`) establishes `NotInRxOrLossReaction`. -/
theorem notInRxOrLossReaction_snoc_barrier {M : Type} (tr : List (Entry M)) (e : Entry M)
    (hnr : e.isReaction = false)
    (hnrecv : ∀ r m, e ≠ .received r m)
    (hnloss : ∀ t y, e ≠ .lossDetected t y) :
    NotInRxOrLossReaction (tr ++ [e]) := by
  intro j hj hdisj
  have hjlt : j < tr.length := by
    have hj_le : j < tr.length + 1 := by simpa using hj
    by_cases hlt : j < tr.length
    · exact hlt
    · have hjeq : j = tr.length := by omega
      subst hjeq
      rcases hdisj with ⟨r, m, h⟩ | ⟨t, y, h⟩
      · simp at h; exact absurd h (hnrecv r m)
      · simp at h; exact absurd h (hnloss t y)
  rw [TcpLayerTopDataRfc.reactionEnd_snoc_nonReaction tr e j hjlt hnr]
  have hle := TcpLayerTopDataRfc.reactionEnd_le_length tr j hjlt
  simp only [List.length_append, List.length_singleton]; omega

/-- `NotInRxOrLossReaction` is preserved by appending ANY non-received, non-lossDetected
entry (including reaction entries `.report`, `.congestion`, `.wire (.cwndReduced _)`). -/
theorem notInRxOrLossReaction_snoc_preserve {M : Type} {tr : List (Entry M)} (e : Entry M)
    (h : NotInRxOrLossReaction tr)
    (hnrecv : ∀ r m, e ≠ .received r m)
    (hnloss : ∀ t y, e ≠ .lossDetected t y) :
    NotInRxOrLossReaction (tr ++ [e]) := by
  intro j hj hdisj
  have hjlt : j < tr.length := by
    have hj_le : j < tr.length + 1 := by simpa using hj
    by_cases hlt : j < tr.length
    · exact hlt
    · have hjeq : j = tr.length := by omega
      subst hjeq
      rcases hdisj with ⟨r, m, h1⟩ | ⟨t, y, h1⟩
      · simp at h1; exact absurd h1 (hnrecv r m)
      · simp at h1; exact absurd h1 (hnloss t y)
  have hdisj' : (∃ r m, tr[j]? = some (.received r m)) ∨ (∃ t y, tr[j]? = some (.lossDetected t y)) := by
    rcases hdisj with ⟨r, m, h1⟩ | ⟨t, y, h1⟩
    · exact Or.inl ⟨r, m, by rwa [List.getElem?_append_left hjlt] at h1⟩
    · exact Or.inr ⟨t, y, by rwa [List.getElem?_append_left hjlt] at h1⟩
  have hlt := h j hjlt hdisj'
  rw [reactionEnd_snoc_of_lt tr e hlt]
  simp only [List.length_append, List.length_singleton]; omega

/-! ## 3. Unified auxiliary entry snoc theorem -/

private theorem prefixes_snoc_local {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  have aux : ∀ acc ys, prefixesAux acc (ys ++ [e]) = prefixesAux acc ys ++ [(acc ++ ys, e)] := by
    intro acc ys; induction ys generalizing acc with
    | nil => simp [prefixesAux]
    | cons y ys ih =>
      simp only [List.cons_append, prefixesAux, List.cons_append]
      rw [ih (acc ++ [y])]; simp [List.append_assoc]
  simpa [prefixes] using aux [] xs

theorem forall_prefixes_snoc {M : Type} {P : List (Entry M) × Entry M → Prop}
    {tr : List (Entry M)} {e : Entry M}
    (h1 : ∀ pe ∈ prefixes tr, P pe) (h2 : P (tr, e)) :
    ∀ pe ∈ prefixes (tr ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc_local, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact h1 pe h
  · exact h2

theorem lt_of_getElem?_snoc_ne {α : Type} {xs : List α} {e a : α} {k : Nat}
    (h : (xs ++ [e])[k]? = some a) (hne : e ≠ a) : k < xs.length := by
  have hlen : k < xs.length + 1 := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  by_contra hge
  have hkeq : k = xs.length := by omega
  subst hkeq; simp at h; exact hne h

theorem range_filter_snoc_false (n : Nat) (p : Nat → Bool) (h : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, h]; simp

/-- Auxiliary timer and handoff entries emitted by the TCP progress path. -/
inductive TimerAuxEntry where
  | timerExpired
  | negativeAdvice
  | reportR1
  | congestion (c : CongestionVars)
  | cwndReduced
  | lowerDeferred (position : UInt32) (syn : Bool)

def TimerAuxEntry.toEntry {M : Type} (t : Nat) : TimerAuxEntry → Entry M
  | .timerExpired => .timerExpired t
  | .negativeAdvice => .negativeAdvice t
  | .reportR1 => .report t .excessiveRetransmission
  | .congestion c => .congestion t c
  | .cwndReduced => .wire (.cwndReduced t)
  | .lowerDeferred position syn => .lowerDeferred t position syn

/-- Entry-specific justification side condition for each `TimerAuxEntry`. -/
def TimerAuxCond {M : Type} (net : Network) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) : TimerAuxEntry → Prop
  | .timerExpired =>
      userTimeoutExpiredAt a tr t = false ∧
      (∀ y, earliestRtoPosition a tr = some y →
        ∀ r2, (thresholds cfg a tr y).2 = some r2 →
        r2ReachedAtTimeout a tr y t r2 = true → probesAnswered a (proj tr) = true) ∧
      (∀ i r m', i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
        r.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        reducedThisWindow a (tr.take i) = false →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          (e'.ecnHoldExpiry? = none)) →
        (r.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat)) ∧
      (probePutOff a tr = true → ∀ r2, (windowThresholds cfg tr).2 = some r2 →
        windowProbesReached a (tr ++ [.timerExpired t]) t r2 = true → windowProbesAnswered a tr = true) ∧
      TcpLayerExpiryInTime.ExpiryInTime cfg.rto a tr t
  | .negativeAdvice => True
  | .reportR1 =>
      (∃ y, (outstanding (sndState a (proj tr)) y = true ∨ earliestRtoPosition a tr = some y) ∧
        reached a tr y t (thresholds cfg a tr y).1 = true ∧
        probesAnswered a (proj tr) = false) ∨
      (windowWaits a tr = true ∧ windowProbesAnswered a tr = false ∧
        windowProbesReached a tr t (windowThresholds cfg tr).1 = true)
  | .congestion c =>
      CongestionStepOk a tr (congestionNow tr) c ∧
      c.smss ≤ sendMssNow net.version a (proj tr) ∧
      (∀ pc, congestionNow tr = some pc → c.cwnd ≤ pc.cwnd + c.smss)
  | .cwndReduced =>
      ∃ j < tr.length,
        (∀ k, j < k → k < tr.length → ∀ t', tr[k]? ≠ some (.wire (.cwndReduced t'))) ∧
        ((∃ t' c pc, tr[j]? = some (.congestion t' c) ∧ congestionNow (tr.take j) = some pc ∧
            c.cwnd < pc.cwnd ∧ isRecoveryDeflation a (tr.take j) = false) ∨
         (∃ t', tr[j]? = some (.timerExpired t')) ∨
         (∃ t' y, tr[j]? = some (.lossDetected t' y)) ∨
         (∃ r m', tr[j]? = some (.received r m') ∧
            r.d.action = .process ∧ r.seg.header.flags.ece = true ∧
            ecnMayMark (proj (tr.take j)) = true ∧
            reducedThisWindow a (tr.take j) = false))
  | .lowerDeferred _ _ => True

/-- Expiry records preserve the path limit and the active IP option floor. -/
theorem smssCap_snoc_timerExpired {M : Type} (lcfg : LocalConfig) (net : Network)
    (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    smssCap lcfg net a (tr ++ [.timerExpired t]) = smssCap lcfg net a tr := by
  have hproj : proj (tr ++ [.timerExpired t]) = proj tr := by
    simp [proj, List.filterMap_append, Entry.event?]
  have hlast {α : Type} (f : UserCall → Option α) :
      lastCall (tr ++ [.timerExpired t]) f = lastCall tr f := by
    simp [lastCall, List.reverse_append, List.filterMap_append]
  have hroutes : returnRoutes (tr ++ [.timerExpired t]) = returnRoutes tr := by
    simp [returnRoutes, List.filterMap_append]
  simp only [smssCap, hproj, routeOptionFloor, userRoute, hlast, hroutes]

#print axioms validTraceUntimed_snoc_cwndReduced
#print axioms notInRxOrLossReaction_snoc_barrier
end TcpLayerTopTimersAuxRfc
