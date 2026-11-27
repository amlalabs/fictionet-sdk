import TcpProtoSpec.Endpoint
import TcpLayerTopDataRfc
import TcpLayerTopHandshakeReclaim
import TcpLayerTopTimersUserTimeout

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

open TcpProtoSpec
open TcpLayerTopHandshakeReclaim (withPrefix_snoc timesOk_snoc agreedOk_of_validTraceUntimed)
open TcpLayerTopTimersUserTimeout (inResponse_append_of_lt)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersAuxRfc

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
  have hcas : crossingAckSeen (p ++ [.cwndReduced t]) = crossingAckSeen p := by
    unfold crossingAckSeen; rw [txs_snoc_cwndReduced, rxs_snoc_cwndReduced]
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
  · intro hany; rw [txs_snoc_cwndReduced] at hany
    have h1 := hTsClk hany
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

private theorem forall_prefixes_snoc {M : Type} {P : List (Entry M) × Entry M → Prop}
    {tr : List (Entry M)} {e : Entry M}
    (h1 : ∀ pe ∈ prefixes tr, P pe) (h2 : P (tr, e)) :
    ∀ pe ∈ prefixes (tr ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc_local, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact h1 pe h
  · exact h2

private theorem lt_of_getElem?_snoc_ne {α : Type} {xs : List α} {e a : α} {k : Nat}
    (h : (xs ++ [e])[k]? = some a) (hne : e ≠ a) : k < xs.length := by
  have hlen : k < xs.length + 1 := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  by_contra hge
  have hkeq : k = xs.length := by omega
  subst hkeq; simp at h; exact hne h

private theorem range_filter_snoc_false (n : Nat) (p : Nat → Bool) (h : p n = false) :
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
          (match e' with | .timerExpired _ => False | _ => True)) →
        (r.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat))
  | .negativeAdvice => True
  | .reportR1 =>
      ∃ y, (outstanding (sndState a (proj tr)) y = true ∨ earliestRtoPosition a tr = some y) ∧
        reached a tr y t (thresholds cfg a tr y).1 = true ∧
        probesAnswered a (proj tr) = false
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
  | .lowerDeferred _ _ =>
      earliestOutstanding a (proj tr) = none ∧ deferredRtoOrigin a tr = none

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

/-- Unified single-step preservation of `EndpointTraceUntimed`,
`NoPendingEndpointObligations`, and `NotInRxOrLossReaction` for each
`TimerAuxEntry` kinds. Note: for `.timerExpired`/`.negativeAdvice` (`isReaction = false`),
`hbar` is NOT needed (`NotInRxOrLossReaction` is established automatically); for
`.reportR1`/`.congestion`/`.cwndReduced`, `hbar` guarantees `reactionEnd` at all prior
`.received`/`.lossDetected` indices is unchanged. -/
theorem endpointTraceUntimed_and_noPending_snoc_aux
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (kind : TimerAuxEntry)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hbar : (kind.toEntry (M := M) t).isReaction = true → NotInRxOrLossReaction tr)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [kind.toEntry t])))
    (hcond : TimerAuxCond net cfg a tr t kind)
    (hrecord : match kind with
      | .congestion c => CongestionRecordOk (cfgOf secret) net a tr c
      | _ => True) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [kind.toEntry t]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [kind.toEntry t]) reopened ∧
    NotInRxOrLossReaction (tr ++ [kind.toEntry t]) := by
  let e : Entry M := kind.toEntry t
  let tr' : List (Entry M) := tr ++ [e]
  have he_time : e.time = t := by cases kind <;> rfl
  have hne_sent : ∀ y n, e ≠ .sent y n := by cases kind <;> (intro _ _ h; simp [e, TimerAuxEntry.toEntry] at h)
  have hne_recv : ∀ y n, e ≠ .received y n := by cases kind <;> (intro _ _ h; simp [e, TimerAuxEntry.toEntry] at h)
  have hne_user : ∀ t0 c, e ≠ .user t0 c := by cases kind <;> (intro _ _ h; simp [e, TimerAuxEntry.toEntry] at h)
  have hne_ref : ∀ t0 c er, e ≠ .refused t0 c er := by cases kind <;> (intro _ _ _ h; simp [e, TimerAuxEntry.toEntry] at h)
  have hne_rtt : ∀ t0 r, e ≠ .rtt t0 r := by cases kind <;> (intro _ _ h; simp [e, TimerAuxEntry.toEntry] at h)
  have hne_icmp : ∀ t0 ie, e ≠ .icmp t0 ie := by cases kind <;> (intro _ _ h; simp [e, TimerAuxEntry.toEntry] at h)
  have hne_loss : ∀ t0 y, e ≠ .lossDetected t0 y := by cases kind <;> (intro _ _ h; simp [e, TimerAuxEntry.toEntry] at h)
  have hne_cl : ∀ t0 c, e ≠ .wire (.closed t0 c) := by cases kind <;> (intro _ _ h; simp [e, TimerAuxEntry.toEntry] at h)
  have htxs_eq : txs (proj tr') = txs (proj tr) := by
    change txs (proj (tr ++ [kind.toEntry t])) = txs (proj tr)
    rw [TcpLayerTopDataRfc.proj_append]
    cases kind <;> dsimp only [TimerAuxEntry.toEntry]
    · change txs (proj tr ++ []) = _; rw [List.append_nil]
    · change txs (proj tr ++ []) = _; rw [List.append_nil]
    · change txs (proj tr ++ []) = _; rw [List.append_nil]
    · change txs (proj tr ++ []) = _; rw [List.append_nil]
    · change txs (proj tr ++ [.cwndReduced t]) = _; exact txs_snoc_cwndReduced (proj tr) t
    · change txs (proj tr ++ []) = _; rw [List.append_nil]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by
    change rxs (proj (tr ++ [kind.toEntry t])) = rxs (proj tr)
    rw [TcpLayerTopDataRfc.proj_append]
    cases kind <;> dsimp only [TimerAuxEntry.toEntry]
    · change rxs (proj tr ++ []) = _; rw [List.append_nil]
    · change rxs (proj tr ++ []) = _; rw [List.append_nil]
    · change rxs (proj tr ++ []) = _; rw [List.append_nil]
    · change rxs (proj tr ++ []) = _; rw [List.append_nil]
    · change rxs (proj tr ++ [.cwndReduced t]) = _; exact rxs_snoc_cwndReduced (proj tr) t
    · change rxs (proj tr ++ []) = _; rw [List.append_nil]
  have hre_rx : ∀ {j : Nat} (r : Rx) (m' : RecvMore), j < tr.length → tr[j]? = some (.received r m') →
      reactionEnd tr' j = reactionEnd tr j := fun {j} r m' hj hget => by
    cases hrx : e.isReaction with
    | false => exact TcpLayerTopDataRfc.reactionEnd_snoc_nonReaction tr e j hj hrx
    | true => exact reactionEnd_snoc_of_lt tr e ((hbar hrx) j hj (Or.inl ⟨r, m', hget⟩))
  have hre_loss : ∀ {j : Nat} (ti : Nat) (y : UInt32), j < tr.length → tr[j]? = some (.lossDetected ti y) →
      reactionEnd tr' j = reactionEnd tr j := fun {j} ti y hj hget => by
    cases hrx : e.isReaction with
    | false => exact TcpLayerTopDataRfc.reactionEnd_snoc_nonReaction tr e j hj hrx
    | true => exact reactionEnd_snoc_of_lt tr e ((hbar hrx) j hj (Or.inr ⟨ti, y, hget⟩))
  have hrto_rx : ∀ {j : Nat} (r : Rx) (m' : RecvMore), j < tr.length → tr[j]? = some (.received r m') →
      rtoAtReaction cfg.rto a tr' j = rtoAtReaction cfg.rto a tr j := fun {j} r m' hj hget => by
    cases hrx : e.isReaction with
    | false => exact TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction cfg.rto a tr e hrx hj
    | true => exact rtoAtReaction_snoc_of_lt cfg.rto a tr e ((hbar hrx) j hj (Or.inl ⟨r, m', hget⟩))
  have hbar' : NotInRxOrLossReaction tr' := by
    cases hrx : e.isReaction with
    | false => exact notInRxOrLossReaction_snoc_barrier tr e hrx hne_recv hne_loss
    | true => exact notInRxOrLossReaction_snoc_preserve e (hbar hrx) hne_recv hne_loss
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, ⟨hIcmp, hIcmpPmtu⟩, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  refine ⟨?_, ?_, hbar'⟩
  -- Part 1: EndpointTraceUntimed
  · refine ⟨?_, ?_, hCfgV, hTsEq, hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro y hy
      rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with h | rfl
      · exact hShape y h
      · cases kind <;> trivial
    -- EntryTimesOk
    · intro i j hij u v hu hv
      have hjlt : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hv).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq
        have hv' : v = e := Option.some.inj (by simpa [tr'] using hv.symm)
        subst hv'
        rw [List.getElem?_append_left (by omega)] at hu
        rw [he_time]; exact ht u (List.mem_of_getElem? hu)
      · rw [List.getElem?_append_left (by omega)] at hu hv
        exact hTimes i j hij u v hu hv
    -- RttClearOk, RetransmitTimingOk
    · exact forall_prefixes_snoc hRttClear (by cases kind <;> trivial)
    · exact forall_prefixes_snoc hRetxTim (by cases kind <;> trivial)
    -- TimeoutResendOk
    · intro i j t0 hij hi hne_o
      dsimp only
      intro y n hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent y n)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hne_o hsack
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hlt
      rw [List.take_append_of_le_length (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] :=
        fun k hik hkj r m' hk => hmid k hik hkj r m' (by rwa [List.getElem?_append_left (by omega)])
      obtain ⟨k, w, o, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne_o y n hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, w, o, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
        by rwa [List.take_append_of_le_length (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne hk (hne_rtt tk r)
      rw [List.getElem?_append_left hklt] at hk
      obtain ⟨j, y, n, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, y, n, hjk, by rwa [List.take_append_of_le_length (by omega)],
        by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, o, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, i, s, o, hij, hi, hr, htsm⟩
      · exact Or.inl ⟨i, s, o, hij, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)], hr,
          by rwa [List.take_append_of_le_length (by omega)]⟩
      · exact Or.inr ⟨by rwa [List.take_append_of_le_length (by omega)], i, s, o, hij,
          by rwa [List.getElem?_append_left (by omega)], hr, htsm⟩
    -- RttPerRttOk
    · intro i j s n r m' hij _ hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv r m')
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss honce
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, rv, hk⟩ := hNoRtt i j s n r m' hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [hre_rx r m' hjlt hj], tk, rv, by rwa [List.getElem?_append_left hklt]⟩
    -- R1Ok
    · intro i j y n z o u hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent z o)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss1
      rw [List.take_append_of_le_length (by omega)] at hss2 hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w p0, tr[k]? = some (.sent w p0) →
          streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg u = false :=
        fun k hik hkj w p0 hk hsw =>
          hmid k hik hkj w p0 (by rwa [List.getElem?_append_left (by omega)])
            (by rwa [List.take_append_of_le_length (by omega)])
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j y n z o u hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [List.getElem?_append_left (by omega)]⟩, fun hron => ?_⟩
      rw [List.take_append_of_le_length (by omega)] at hron
      obtain ⟨k2, t2, h2s, h2r, hk2⟩ := hrep hron
      have hk2lt : k2 < tr.length := by have := h2s.1; omega
      refine ⟨k2, t2, ⟨h2s.1, ?_, ?_⟩,
        by rw [List.take_append_of_le_length (by omega : k2 ≤ tr.length)]; exact h2r,
        by rwa [List.getElem?_append_left hk2lt]⟩
      · intro l hkl hlj
        rw [List.take_append_of_le_length (by omega : l ≤ tr.length),
          List.take_append_of_le_length (by omega : j ≤ tr.length)]
        exact h2s.2.1 l hkl hlj
      · intro l r m hkl hlj hl ha hp
        rw [List.getElem?_append_left (by omega)] at hl
        rw [List.take_append_of_le_length (by omega : l ≤ tr.length),
          List.take_append_of_le_length (by omega : l + 1 ≤ tr.length)]
        exact h2s.2.2 l r m hkl hlj hl ha hp
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent z n)
        rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
      · by_cases hilt : i < tr.length
        · rw [List.getElem?_append_left hilt] at hi
          rw [List.take_append_of_le_length (by omega)] at heo hr2 hreach hpa
          have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
          obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
          rcases hk with hk | ⟨hp, hpo, hk⟩
          · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt],
              Or.inl (by rwa [List.getElem?_append_left hklt])⟩
          · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            refine ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], Or.inr ⟨?_, ?_, ?_⟩⟩
            · rw [List.take_append_of_le_length (by omega)]; exact hp
            · rw [List.take_append_of_le_length (by omega)]; exact hpo
            · rwa [List.getElem?_append_left hklt]
        · have hieq : i = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
          subst hieq
          cases kind with
          | negativeAdvice | reportR1 | congestion _ | cwndReduced | lowerDeferred _ _ => simp [tr', e, TimerAuxEntry.toEntry] at hi
          | timerExpired =>
            simp only [tr', e, TimerAuxEntry.toEntry, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.timerExpired.injEq] at hi
            subst hi
            rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at heo hr2 hreach hpa
            have hpa_t := hcond.2.1 y heo r2 hr2 hreach
            rw [hpa] at hpa_t; cases hpa_t
    -- TimeoutCloseOk
    · intro i ti c hc hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti c)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)]
      rcases hTimClose i ti c hc hi with ⟨j, te, y, r2, hir, hj, hrest⟩ | h2 | h3
      · have hjlt : j < i := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], ?_⟩
        rw [List.take_append_of_le_length (by omega)]
        exact hrest
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    -- KeepAliveOk
    · exact forall_prefixes_snoc hKeepAlive (by cases kind <;> trivial)
    -- CongestionRecordsOk
    · exact hCongRec.snoc_nonSend hne_sent (fun ti c same => by
        cases kind <;> simp [e, TimerAuxEntry.toEntry] at same
        rcases same with ⟨_, rfl⟩
        exact hrecord)
    -- CaPerRttOk
    · intro i j s n r m' hij hi hj hss hout
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv r m')
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
      have hre_eq := hre_rx r m' hjlt hj
      have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr j hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      dsimp only
      rw [hre_eq, TcpLayerTopHandshakeReclaim.maxSmssInRange_snoc_lt tr e hhi_lt]
      simp only [tr', List.length_append, List.length_singleton]
      rw [range_filter_snoc_false tr.length _ (by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n r m' hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
    -- CwndBoundOk
    · exact forall_prefixes_snoc hCwndBnd (by cases kind <;> trivial)
    -- EceTimerOk
    · refine ⟨fun i r m' hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i r m' hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hmay hred hcv
        rw [List.take_append_of_le_length (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i r m' hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [hrto_rx r m' hilt hi]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hmay hred hcv
        rw [hrto_rx r m' hilt hi]
        by_cases hklt : k < tr.length
        · rw [List.getElem?_append_left hklt] at hk
          have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
              (match e' with | .timerExpired _ => False | _ => True) :=
            fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [List.getElem?_append_left (by omega)])
          exact hEceTim.2 i r m' hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
        · have hkeq : k = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hk).1; simp [tr'] at this; omega
          subst hkeq
          cases kind with
          | negativeAdvice | reportR1 | congestion _ | cwndReduced | lowerDeferred _ _ => simp [tr', e, TimerAuxEntry.toEntry] at hk
          | timerExpired =>
            simp only [tr', e, TimerAuxEntry.toEntry, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.timerExpired.injEq] at hk
            subst hk
            exact hcond.2.2 i r m' hilt hi hact hece hmay hred cv hcv hcwnd
              (fun j hij hjlt e' hj => hmid j hij hjlt e' (by rwa [List.getElem?_append_left hjlt]))
    -- EcnResponseOk
    · intro i r m' pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hest hmay hcv hred
      rw [List.take_append_of_le_length (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i r m' pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
        by rwa [List.take_append_of_le_length (by omega)],
        by rwa [List.take_append_of_le_length (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j y n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect j y n hij hj hnsyn hnd hnp => ?_,
        fun i r m' pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent y n)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hcv hrec hect
        rw [List.take_append_of_le_length (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j y n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent y n)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hest hect
        rw [List.take_append_of_le_length (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect j y n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hest hmay hect hcv hred
        rw [List.take_append_of_le_length (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i r m' pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · by_cases hilt : i < tr.length
        · rw [List.getElem?_append_left hilt] at hi
          obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
          refine ⟨j, hji, fun k hjk hki tk => by rw [List.getElem?_append_left (by omega)]; exact hmid k hjk hki tk, ?_⟩
          rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨r, m', hj, h1, h2, h3, h4⟩
          · exact Or.inl ⟨t', cv, pc, by rwa [List.getElem?_append_left (by omega)],
              by rwa [List.take_append_of_le_length (by omega)], hlt, by rwa [List.take_append_of_le_length (by omega)]⟩
          · exact Or.inr (Or.inl ⟨t', by rwa [List.getElem?_append_left (by omega)]⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [List.getElem?_append_left (by omega)]⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨r, m', by rwa [List.getElem?_append_left (by omega)], h1, h2,
              by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩))
        · have hieq : i = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
          subst hieq
          cases kind with
          | timerExpired | negativeAdvice | reportR1 | congestion _ | lowerDeferred _ _ => simp [tr', e, TimerAuxEntry.toEntry] at hi
          | cwndReduced =>
            obtain ⟨j, hjlt, hmid, hdisj⟩ := hcond
            refine ⟨j, hjlt, fun k hjk hkl tk => by rw [List.getElem?_append_left hkl]; exact hmid k hjk hkl tk, ?_⟩
            rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨r, m', hj, h1, h2, h3, h4⟩
            · exact Or.inl ⟨t', cv, pc, by rwa [List.getElem?_append_left hjlt],
                by rwa [List.take_append_of_le_length (by omega)], hlt, by rwa [List.take_append_of_le_length (by omega)]⟩
            · exact Or.inr (Or.inl ⟨t', by rwa [List.getElem?_append_left hjlt]⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [List.getElem?_append_left hjlt]⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨r, m', by rwa [List.getElem?_append_left hjlt], h1, h2,
                by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun r m' hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i r m' hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 r m' hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl)
        rw [List.getElem?_append_left hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt]⟩
    -- UrgentReportOk
    · intro i r m' hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i r m' hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_rx r m' hilt hi],
        by rwa [List.getElem?_append_left hklt], hn⟩
    -- SendUrgentOk
    · exact forall_prefixes_snoc hSendUrg (by cases kind <;> trivial)
    -- WindowUpdateBackedOk
    · intro i y n hi
      dsimp only
      intro hba hwu hall j tj o hji hj hack hnsyn hnrst_t hmid
      have hilt := lt_of_getElem?_snoc_ne hi (hne_sent y n)
      have hjlt : j < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hba hwu hall ⊢
      rw [List.take_append_of_le_length (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ w p0, tr[k]? = some (.sent w p0) →
          !(w.seg.header.flags.ack && !w.seg.header.flags.syn && !w.seg.header.flags.rst) :=
        fun k hjk hki w p0 hk => hmid k hjk hki w p0 (by rwa [List.getElem?_append_left (by omega)])
      exact hWinUpd i y n hi hba hwu hall j tj o hji hj hack hnsyn hnrst_t hmid'
    -- UserCallsStateOk
    · exact forall_prefixes_snoc hUserState (by cases kind <;> trivial)
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j y n hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti ci)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j y n hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun y n hy => ?_, fun y n hy => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hy
            rcases hy with h | h
            · exact hs y n h
            · exact absurd h.symm (hne_sent y n)
          · rw [List.mem_append, List.mem_singleton] at hy
            rcases hy with h | h
            · exact hr y n h
            · exact absurd h.symm (hne_recv y n)
        · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent y n)
          rw [List.getElem?_append_left hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
              w.seg.header.flags.syn = false :=
            fun k hik hkj w o hk => hmid k hik hkj w o (by rwa [List.getElem?_append_left (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j y n hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
            fun o hjn => haddr o (by rwa [List.getElem?_append_left hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent y n)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j y n hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [List.getElem?_append_left (by omega)]⟩
    -- PushOk
    · intro hnf; exact forall_prefixes_snoc (hPush hnf) (by cases kind <;> trivial)
    -- IcmpOk
    · refine ⟨?_, ?_⟩
      · refine ⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩
        · have hilt := lt_of_getElem?_snoc_ne hi (by cases kind <;> simp [e, TimerAuxEntry.toEntry])
          rw [List.getElem?_append_left hilt] at hi
          exact hIcmp.1 i ti ci hi
        · have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie)
          rw [List.getElem?_append_left hilt] at hi
          refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
          · rw [List.take_append_of_le_length (by omega)] at hinf hron
            have hi1 : i + 1 < tr.length := hNoIcmp i ti ie hi hsoft hinf hron
            obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
            exact ⟨t', by rwa [List.getElem?_append_left hi1]⟩
          · refine ⟨fun y n hk hrst => ?_, fun tk hk => ?_⟩
            · have hklt := lt_of_getElem?_snoc_ne hk (hne_sent y n)
              have hi1 : i + 1 < tr.length := by omega
              rw [List.getElem?_append_left hklt] at hk
              rw [List.take_append_of_le_length (by omega)]
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [List.getElem?_append_left (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 y n hk hrst
            · have hklt := lt_of_getElem?_snoc_ne hk (hne_cl tk .abort)
              have hi1 : i + 1 < tr.length := by omega
              rw [List.getElem?_append_left hklt] at hk
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [List.getElem?_append_left (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
      · apply hIcmpPmtu.append_neutral [e]
        · intro i ti ie hi
          have same := List.mem_singleton.mp (List.mem_of_getElem? hi)
          exact hne_icmp ti ie same.symm
        · intro i ti lim hi
          have same := List.mem_singleton.mp (List.mem_of_getElem? hi)
          cases kind <;> simp [e, TimerAuxEntry.toEntry] at same
    -- IpFieldsOk
    · exact forall_prefixes_snoc hIpFields (by cases kind <;> trivial)
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, recoveryRoundOk_snoc_nonSend hLossRec.2.1 hne_sent,
        fun i r m' hi hrep _ => ?_, fun i r m' hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n r m' hi hrep i' hii' hi'j hi' hss r' m'' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hmin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_loss ti y hilt hi],
          by rwa [List.getElem?_append_left hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i r m' hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_rx r m' hilt hi],
          by rwa [List.getElem?_append_left hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hrep
        have hre_i := hre_rx r m' hilt hi
        rw [hre_i] at hrek hmid
        by_cases hklt : k < tr.length
        · rw [List.getElem?_append_left hklt] at hk
          rw [List.take_append_of_le_length (by omega)] at hcub hpc
          have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
              (match e' with
               | .lossDetected _ _ | .timerExpired _ => False
               | .congestion _ c' => reactionEnd tr i ≤ j → ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
               | _ => True) := by
            intro j hij hjk e' hj
            have h0 := hmid j hij hjk e' (by rwa [List.getElem?_append_left (by omega)])
            cases e' with
            | congestion _ c' =>
              intro hle pc' hpc'
              exact h0 hle pc' (by rwa [List.take_append_of_le_length (by omega)])
            | _ => exact h0
          exact hLossRec.2.2.2.1 i r m' hi hrep k tk cv hrek hk hcub hmid' pc hpc
        · have hkeq : k = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hk).1; simp [tr'] at this; omega
          subst hkeq
          rw [List.take_append_of_le_length (le_refl _), List.take_length] at hpc
          simp [tr'] at hk
          cases kind <;> simp [e, TimerAuxEntry.toEntry] at hk
          obtain ⟨rfl, rfl⟩ := hk
          exact hcond.2.2 pc hpc
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv r' m'')
        have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        have hi'lt : i' < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hi'lt] at hi'
        rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hrep
        rw [List.take_append_of_le_length (by omega)] at hss
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
        have hre_i := hre_rx r m' hilt hi
        have hre_eq := hre_rx r' m'' hjlt hj
        have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr j hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre_eq, hre_i] at hmid
        rw [hre_eq]
        rw [TcpLayerTopHandshakeReclaim.maxSmssInRange_snoc_lt tr e hhi_lt]
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc_false tr.length _ (by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' => reactionEnd tr i ≤ k → ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have h0 := hmid k hik hkh e' (by rwa [List.getElem?_append_left (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hle pc' hpc'
            exact h0 hle pc' (by rwa [List.take_append_of_le_length (by omega)])
          | _ => exact h0
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n r m' hi hrep i' hii' hi'j hi' hss r' m'' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [hre_loss ti y hilt hi],
          by rwa [List.getElem?_append_left hklt], hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_sent s n)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hss hep hmin
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc_false tr.length _ (by
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
          cases kind <;> simp [e, TimerAuxEntry.toEntry])]
        refine le_trans (le_of_eq (congrArg List.length ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin)
        apply List.filter_congr
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp hk
        rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
    -- LocalAddressOk
    · intro i j y n hij hj
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent y n)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j y n hij hj
      exact ⟨fun w o hi => h1 w o (by rwa [List.getElem?_append_left hilt] at hi),
        fun w o hi => h2 w o (by rwa [List.getElem?_append_left hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro r m' hr
      rw [List.mem_append, List.mem_singleton] at hr
      rcases hr with h | h
      · exact hRetRoute r m' h
      · exact absurd h.symm (hne_recv r m')
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact forall_prefixes_snoc hSendData (by cases kind <;> trivial)
    · exact forall_prefixes_snoc hSendAfter (by cases kind <;> trivial)
    · exact forall_prefixes_snoc hFinAfter (by cases kind <;> trivial)
    · exact forall_prefixes_snoc hAbortCall (fun _ => by cases kind <;> trivial)
    · exact forall_prefixes_snoc hRecvData (by cases kind <;> trivial)
    -- AbortCloseOk
    · intro i ti hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .abort)
      rw [List.getElem?_append_left hilt] at hi
      rcases hAbortClose i ti hi with
        ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
        ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
      · exact Or.inl ⟨j, hji, tj, by rwa [List.getElem?_append_left (by omega)]⟩
      · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [List.getElem?_append_left (by omega)], hrec,
          by rw [htxs_eq]; exact ht1, by rw [hrxs_eq]; exact hr1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [List.getElem?_append_left (by omega)], hhard,
          by rwa [List.take_append_of_le_length (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [List.getElem?_append_left (by omega)]⟩))))
      · have hjl := TcpProtoSpec.lt_of_inResponse hji
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
          by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩))))
    -- RefusedOk
    · exact forall_prefixes_snoc hRefused (by cases kind <;> trivial)
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .userClose)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt]⟩
    -- LossDetectedOk, SynRequiresOpenOk
    · exact forall_prefixes_snoc hLossDet (by cases kind <;> trivial)
    · exact forall_prefixes_snoc hSynReq (by cases kind <;> trivial)
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · by_cases hilt : i < tr.length
        · rw [List.getElem?_append_left hilt] at hi
          rw [List.take_append_of_le_length (by omega)] at hexp
          have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
            have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt],
              fun j hij hjk y n => by rw [List.getElem?_append_left (by omega)]; exact hns j hij hjk y n⟩
          · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
            have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt]⟩
        · have hieq : i = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
          subst hieq
          cases kind with
          | negativeAdvice | reportR1 | congestion _ | cwndReduced | lowerDeferred _ _ => simp [tr', e, TimerAuxEntry.toEntry] at hi
          | timerExpired =>
            simp only [tr', e, TimerAuxEntry.toEntry, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.timerExpired.injEq] at hi
            subst hi
            rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hcond.1] at hexp
            cases hexp
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .timeout)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [List.getElem?_append_left hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_append_of_lt tr [e] hklt])
        · exact Or.inr ⟨j, te, hji, by rwa [List.getElem?_append_left (by omega)],
            by rwa [inResponse_append_of_lt tr [e] hilt], by rwa [inResponse_append_of_lt tr [e] hklt]⟩
    -- ReportSoundOk
    · intro i ti r hi
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        have hrs := hRepSound i ti r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tc, cl, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], hfin⟩
        | aborted =>
          rcases hrs with ⟨j, y, n, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
            ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, y, n, by rwa [inResponse_append_of_lt tr [e] hilt],
              by rwa [List.getElem?_append_left (by omega)], hact⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_of_lt tr [e] hilt],
              by rwa [List.getElem?_append_left (by omega)]⟩)
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_of_lt tr [e] hilt],
              by rwa [List.getElem?_append_left (by omega)]⟩))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_append_of_lt tr [e] hilt],
              by rwa [List.getElem?_append_left (by omega)]⟩)))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_append_of_lt tr [e] hilt],
              by rwa [List.getElem?_append_left (by omega)]⟩)))
        | refused =>
          obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], hact,
            by rwa [List.take_append_of_le_length (by omega)]⟩
        | closing =>
          obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tu, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)],
            by rwa [List.take_append_of_le_length (by omega)]⟩
        | urgent n =>
          obtain ⟨j, y, o, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
          exact ⟨j, y, o, hji, by rwa [hre_rx y o (by omega) hj],
            by rwa [List.getElem?_append_left (by omega)], hact,
            by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)],
            uOff, by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)],
            by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, t0, ie, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], h1, h2, h3, h4,
            by rwa [List.take_append_of_le_length (by omega)]⟩
        | excessiveRetransmission =>
          rw [List.take_append_of_le_length (by omega)]; exact hrs
        | userTimeout =>
          rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, te, by rwa [inResponse_append_of_lt tr [e] hilt],
              by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, by rwa [inResponse_append_of_lt tr [e] hilt],
              by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        cases kind with
        | timerExpired | negativeAdvice | congestion _ | cwndReduced | lowerDeferred _ _ => simp [tr', e, TimerAuxEntry.toEntry] at hi
        | reportR1 =>
          simp only [tr', e, TimerAuxEntry.toEntry, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
          exact hcond
    · exact timestampOfferOk_snoc (fun x m same => (hne_sent x m same).elim)
        (fun x m same => (hne_recv x m same).elim) hTsOffer
    · exact hChallenge.snoc_nonReceive hne_recv
    · exact hIsn.snoc_nonSend hne_sent
  -- Part 2: NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r m' hi hact
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      have := hNoReset i r m' hi hact; simp only [List.length_append, List.length_singleton]; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl)
      rw [List.getElem?_append_left hilt] at hi
      have := hNoClosed i ti cl hi hfin; simp only [List.length_append, List.length_singleton]; omega
    · intro i r m' hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i r m' hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_rx r m' hilt hi],
        by rwa [List.getElem?_append_left hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hinf hron
      have := hNoIcmp i ti ie hi hsoft hinf hron; simp only [List.length_append, List.length_singleton]; omega
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [List.length_append, List.length_singleton]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at heo hr2 hreach hpa
        have := hNoR2 i ti hi y heo r2 hr2 hreach hpa; simp only [List.length_append, List.length_singleton]; omega
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        cases kind with
        | negativeAdvice | reportR1 | congestion _ | cwndReduced | lowerDeferred _ _ => simp [tr', e, TimerAuxEntry.toEntry] at hi
        | timerExpired =>
          simp only [tr', e, TimerAuxEntry.toEntry, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.timerExpired.injEq] at hi
          subst hi
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at heo hr2 hreach hpa
          have hpa_t := hcond.2.1 y heo r2 hr2 hreach
          rw [hpa] at hpa_t; cases hpa_t
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_loss ti y hilt hi],
        by rwa [List.getElem?_append_left hklt], hle⟩
    · intro i r m' hi hrep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i r m' hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_rx r m' hilt hi],
        by rwa [List.getElem?_append_left hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [hre_loss ti y hilt hi],
        by rwa [List.getElem?_append_left hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n r m' hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv r m')
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss honce
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, rv, hk⟩ := hNoRtt i j s n r m' hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [hre_rx r m' hjlt hj], tk, rv, by rwa [List.getElem?_append_left hklt]⟩
    · intro i ti hi hexp
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hexp
        have := hNoUtExp i ti hi hexp; simp only [List.length_append, List.length_singleton]; omega
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        cases kind with
        | negativeAdvice | reportR1 | congestion _ | cwndReduced | lowerDeferred _ _ => simp [tr', e, TimerAuxEntry.toEntry] at hi
        | timerExpired =>
          simp only [tr', e, TimerAuxEntry.toEntry, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.timerExpired.injEq] at hi
          subst hi
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hcond.1] at hexp
          cases hexp
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .timeout)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [List.getElem?_append_left hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_append_of_lt tr [e] hklt])
      · exact Or.inr ⟨j, te, hji, by rwa [List.getElem?_append_left (by omega)],
          by rwa [inResponse_append_of_lt tr [e] hilt], by rwa [inResponse_append_of_lt tr [e] hklt]⟩

/-- Recording a first handoff preserves the endpoint trace and its completed
obligations. The marker only introduces the retry clock for the next expiry. -/
theorem endpointTraceUntimed_and_noPending_snoc_firstDeferred
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (position : UInt32) (syn : Bool)
    (valid : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (done : NoPendingEndpointObligations cfg a tr reopened)
    (times : ∀ entry ∈ tr, entry.time ≤ t)
    (noFlight : earliestOutstanding a (proj tr) = none)
    (noDeferred : deferredRtoOrigin a tr = none) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.lowerDeferred t position syn]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [.lowerDeferred t position syn]) reopened := by
  have kept : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ [.lowerDeferred t position syn])) := by
    rw [proj_snoc_lowerDeferred]
    exact valid.2.2.2.2.1
  obtain ⟨trace, pending, _⟩ := endpointTraceUntimed_and_noPending_snoc_aux
    cfgOf secret net tolPpm cfg a tr reopened t
    (.lowerDeferred position syn) valid done times (fun impossible => by cases impossible)
    kept ⟨noFlight, noDeferred⟩ trivial
  exact ⟨trace, pending⟩

#print axioms validTraceUntimed_snoc_cwndReduced
#print axioms notInRxOrLossReaction_snoc_barrier
#print axioms endpointTraceUntimed_and_noPending_snoc_aux
#print axioms endpointTraceUntimed_and_noPending_snoc_firstDeferred

end TcpLayerTopTimersAuxRfc
