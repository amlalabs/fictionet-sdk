import TcpLayerTopHandshakeUserTrace
import TcpProtoSpec.WireRoundTrip

/-! # Pure `TcpProtoSpec` reclaim-close & finishing lemmas

100% pure `TcpProtoSpec` + `WireRoundTrip` (ZERO dependence on `RfcFormTcpCalls`
or `TcpLayerTopInv`).

Proves that any live endpoint trace `tr` satisfying `EndpointTraceUntimed` and
`NoPendingEndpointObligations` with no missed ACK deadline by `t` can be
finished at time `t` by pure `Own` events:

* `endpointTraceUntimed_and_noPending_snoc_reclaimed`: appending `.reclaimed t`
  preserves `EndpointTraceUntimed` and `NoPendingEndpointObligations`.
* `validFinishedTrace_snoc_closed_abort`: appending `.closed t .abort` (when
  `abortMayRst → pendingAbort`) yields `ValidFinishedTrace`.
* `endpointFinished_snoc_closed_abort`: appending `Entry.wire (.closed t .abort)`
  to any `tr` having `.reclaimed t` at `j_recl < tr.length` (with no `.icmp`
  after `j_recl`) yields `EndpointFinished`.
* `endpointFinished_snoc_reclaimed_closed_abort`: corollary for `abortMayRst = false`
  (`Listen`, `SynSent`, `Closing`, `LastAck`, `TimeWait`) appending
  `[.reclaimed t, .wire (.closed t .abort)]`.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeReclaim

theorem property_append_of_snoc {α : Type} {P : List α → Prop} {log suffix : List α}
    (base : P log) (step : ∀ leading e, e ∈ suffix → P (log ++ leading) → P (log ++ leading ++ [e])) :
    P (log ++ suffix) := by
  induction suffix using List.reverseRecOn with
  | nil => simpa using base
  | append_singleton leading e ih =>
    rw [← List.append_assoc]
    exact step leading e (List.mem_append_right _ (List.mem_singleton_self _))
      (ih fun pre current inPrefix => step pre current (List.mem_append_left _ inPrefix))

/-! ## Basic snoc helper lemmas -/

theorem proj_snoc_reclaimed {M : Type} (tr : List (Entry M)) (t : Nat) :
    proj (tr ++ [Entry.reclaimed t]) = proj tr := by
  unfold proj
  simp [List.filterMap_append, Entry.event?]

theorem proj_snoc_closed {M : Type} (tr : List (Entry M)) (t : Nat) (c : CloseCause) :
    proj (tr ++ [Entry.wire (.closed t c)]) = proj tr ++ [.closed t c] := by
  unfold proj
  simp [List.filterMap_append, Entry.event?]

theorem reactionEnd_snoc_nonReaction {M : Type} (tr : List (Entry M)) (e : Entry M)
    (hnr : e.isReaction = false) {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [e]) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  have hle : j + 1 ≤ tr.length := by omega
  rw [List.drop_append_of_le_length hle]
  rw [takeWhile_append_false Entry.isReaction (tr.drop (j + 1)) e hnr]

theorem rtoAtReaction_snoc_nonReaction {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M) (hnr : e.isReaction = false)
    {i : Nat} (hi : i < tr.length) :
    rtoAtReaction p a (tr ++ [e]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction
  rw [reactionEnd_snoc_nonReaction tr e hnr hi, take_snoc_le tr _ (reactionEnd_le_length tr hi)]

private theorem range_filter_snoc {n : Nat} {p : Nat → Bool} (hlast : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]
  simp [hlast]

theorem maxSmssInRange_snoc_lt {M : Type} (tr : List (Entry M)) (e : Entry M)
    {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [e]) lo hi = maxSmssInRange tr lo hi := by
  unfold maxSmssInRange
  simp only [List.length_append, List.length_singleton]
  have hfilt :
      (List.range (tr.length + 1)).filter (fun k => decide (lo < k ∧ k ≤ hi)) =
        (List.range tr.length).filter (fun k => decide (lo < k ∧ k ≤ hi)) :=
    range_filter_snoc (by simp; omega)
  rw [hfilt]
  congr 1
  apply List.filterMap_congr
  intro k hk
  have hmem := List.mem_filter.mp hk
  have hklt : k < tr.length := List.mem_range.mp hmem.1
  rw [getElem?_snoc_lt hklt]

private theorem forall_prefixes_snoc {α : Type} {P : List α × α → Prop} {xs : List α} {e : α}
    (hxs : ∀ pe ∈ prefixes xs, P pe) (he : P (xs, e)) :
    ∀ pe ∈ prefixes (xs ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact hxs pe h
  · exact he

theorem withPrefixAux_append_snoc (acc xs : List Event) (e : Event) :
    withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x rest ih =>
    simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.nil_append]

theorem withPrefix_snoc (xs : List Event) (e : Event) :
    withPrefix (xs ++ [e]) = withPrefix xs ++ [(xs, e)] := by
  unfold withPrefix
  simpa using withPrefixAux_append_snoc [] xs e

theorem rxs_snoc_closed (p : List Event) (t : Nat) (c : CloseCause) :
    rxs (p ++ [.closed t c]) = rxs p := by
  simp [rxs, List.filterMap_append, Event.rx?]

theorem txs_snoc_closed (p : List Event) (t : Nat) (c : CloseCause) :
    txs (p ++ [.closed t c]) = txs p := by
  simp [txs, List.filterMap_append, Event.tx?]

theorem sndState_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (c : CloseCause) :
    sndState a (p ++ [.closed t c]) = sndState a p := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem receiveState_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (c : CloseCause) :
    receiveState a (p ++ [.closed t c]) = receiveState a p := by
  unfold receiveState
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem owedReplies_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (c : CloseCause) :
    owedReplies a (p ++ [.closed t c]) = [] := by
  unfold owedReplies
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem ended_snoc_closed (p : List Event) (t : Nat) (c : CloseCause) :
    ended (p ++ [.closed t c]) = true := by
  unfold ended
  rw [withPrefix_snoc, List.any_append]
  simp

theorem pendingAbort_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (c : CloseCause) :
    pendingAbort a (p ++ [.closed t c]) = false := by
  simp [pendingAbort]

theorem bytesSent_snoc_closed (p : List Event) (t : Nat) (c : CloseCause) (t0 : Nat) :
    bytesSent (p ++ [.closed t c]) t0 = bytesSent p t0 := by
  simp [bytesSent, txs_snoc_closed]

theorem ourSyns_snoc_closed (p : List Event) (t : Nat) (c : CloseCause) :
    ourSyns (p ++ [.closed t c]) = ourSyns p := by
  simp [ourSyns, txs_snoc_closed]

theorem acksSpent_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (c : CloseCause) :
    acksSpent a (p ++ [.closed t c]) = acksSpent a p := by
  unfold acksSpent
  rw [withPrefix_snoc, List.filter_append]
  simp

theorem timesOk_snoc (p : List Event) (e : Event)
    (hp : TimesOk p) (ht : ∀ x ∈ p, x.time ≤ e.time) : TimesOk (p ++ [e]) := by
  induction p with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨ht a (List.mem_singleton_self a), trivial⟩
    | cons b rest' =>
      exact ⟨hp.1, ih hp.2 (fun x hx => ht x (List.mem_cons_of_mem a hx))⟩

theorem agreedOk_snoc_closed (v : IpVersion) (r : Nat) (p : List Event) (t : Nat)
    (c : CloseCause) (a : Agreed) (h : AgreedOk v r p a) :
    AgreedOk v r (p ++ [.closed t c]) a := by
  have hrxs : rxs (p ++ [.closed t c]) = rxs p := rxs_snoc_closed p t c
  have htxs : txs (p ++ [.closed t c]) = txs p := txs_snoc_closed p t c
  have hps : peerSyn (p ++ [.closed t c]) = peerSyn p := by unfold peerSyn; rw [hrxs]
  have hpss : peerSyns (p ++ [.closed t c]) = peerSyns p := by
    unfold peerSyns
    rw [hrxs, withPrefix_snoc, List.findSome?_append]
    simp
  have hoss : ourSyns (p ++ [.closed t c]) = ourSyns p := ourSyns_snoc_closed p t c
  have hhs : handshakeSeen (p ++ [.closed t c]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hoss]
  have hcs : crossingSyns (p ++ [.closed t c]) = crossingSyns p := by
    unfold crossingSyns; rw [hoss, hrxs]
  have hws : windowScaleSeen (p ++ [.closed t c]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hoss]
  have hcas : crossingAckSeen (p ++ [.closed t c]) = crossingAckSeen p := by
    unfold crossingAckSeen; rw [htxs, hrxs]
  have hcos : crossingOptionsSettled (p ++ [.closed t c]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [hcas, hoss, hpss]
  unfold AgreedOk at h ⊢
  rw [hps, hhs, hpss, hoss, hcs, hws, hcos]
  exact h

theorem entry_time_le_of_proj {M : Type} {tr : List (Entry M)} {t : Nat}
    (ht : ∀ e ∈ tr, e.time ≤ t) :
    ∀ ev ∈ proj tr, ev.time ≤ t := by
  intro ev hev
  unfold proj at hev
  obtain ⟨ent, hent, heq⟩ := List.mem_filterMap.mp hev
  have h1 := ht ent hent
  cases ent with
  | sent x m => simp [Entry.event?] at heq; subst heq; exact h1
  | received x m => simp [Entry.event?] at heq; subst heq; exact h1
  | wire w => simp [Entry.event?] at heq; subst heq; exact h1
  | user t uc =>
    cases uc <;> simp [Entry.event?] at heq
    subst heq; exact h1
  | _ => simp [Entry.event?] at heq

theorem agreedOk_of_validTraceUntimed {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {p : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a p) :
    AgreedOk net.version (cfgOf secret).rcvShiftWanted p a := by
  cases p with
  | nil =>
    exact ⟨fun ps hps => by simp [peerSyn, rxs] at hps,
      fun hhs => by simp [handshakeSeen, peerSyn, ourSyns, rxs, txs] at hhs⟩
  | cons x rest =>
    have hne : (x :: rest) ≠ [] := List.cons_ne_nil _ _
    obtain ⟨init, last, hsplit⟩ := (List.eq_nil_or_concat (x :: rest)).resolve_left hne
    rw [List.concat_eq_append] at hsplit
    have hmem : (init, last) ∈ withPrefix (x :: rest) := by
      rw [hsplit, withPrefix_snoc]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have hev := hv.2.2.2.2.2.2.2.2.2.2 (init, last) hmem
    rw [hsplit]
    exact hev.1

/-! ## `ValidFinishedTrace` on `p ++ [.closed t .abort]` -/

theorem validFinishedTrace_snoc_closed_abort {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (t : Nat)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hackd : AckDeadlinesOk a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hclose_ok : abortMayRst a p = true → pendingAbort a p = true)
    (hnla : ¬ (lastAck a p = true ∧ ourFinAcked a p = true))
    (hntw : ¬ (timeWait a p = true ∧ twAnchor a p + 2 * mslMs ≤ t))
    (hno_missed : ∀ i r, p[i]? = some (.received r) → needsAck a (p.take i) r = true →
      (∃ k tx, i < k ∧ p[k]? = some (.sent tx) ∧ tx.t < r.t + ackDelayMs ∧
        acksRx a (p.take i) r tx = true) ∨
      t < r.t + ackDelayMs) :
    ValidFinishedTrace cfgOf secret net tolPpm a (p ++ [.closed t .abort]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hvt : ValidTrace cfgOf secret net tolPpm a (p ++ [.closed t .abort]) := by
    refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ConnectionPortsOk at hPorts ⊢
      dsimp only at hPorts ⊢
      rw [List.filterMap_append]
      simpa using hPorts
    · intro cap hc; rw [sndState_snoc_closed]; exact hCap cap hc
    · exact timesOk_snoc p (.closed t .abort) hTimes ht
    · intro hany
      rw [txs_snoc_closed] at hany
      have h1 := hTsClk hany
      have hfn : bytesSent (p ++ [.closed t .abort]) = bytesSent p := by
        funext t0; exact bytesSent_snoc_closed p t .abort t0
      rw [hfn]; exact h1
    · intro hne_syn
      rw [ourSyns_snoc_closed] at hne_syn
      exact hIsn hne_syn
    · intro i j r hij hi hna ⟨e, hj, hle⟩
      have hjlt : j < p.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
      have hilt : i < p.length := by omega
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le p _ (by omega)] at hna
      by_cases hjeq : j = p.length
      · subst hjeq
        have he' : e = .closed t .abort := Option.some.inj (by simpa using hj.symm)
        subst he'
        rcases hno_missed i r hi hna with ⟨k, tx, hik, hk, hkt, hacks⟩ | hlt_t
        · have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tx, hik, hklt, by rwa [getElem?_snoc_lt hklt], hkt, by rwa [take_snoc_le p _ (by omega)]⟩
        · exact False.elim (by simp [Event.time] at hle; omega)
      · have hj' : j < p.length := by omega
        rw [getElem?_snoc_lt hj'] at hj
        obtain ⟨k, tx, hik, hkj, hk, hkt, hacks⟩ := hackd i j r hij hi hna ⟨e, hj, hle⟩
        exact ⟨k, tx, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hkt, by rwa [take_snoc_le p _ (by omega)]⟩
    · refine ⟨?_, ?_⟩
      · intro n
        by_cases hn : n ≤ p.length
        · rw [take_snoc_le p _ hn]; exact hAckCnt.1 n
        · have htk : (p ++ [Event.closed t .abort]).take n = p ++ [Event.closed t .abort] :=
            List.take_of_length_le (by simp; omega)
          rw [htk, acksSpent_snoc_closed, rxs_snoc_closed]
          have := hAckCnt.1 p.length
          rwa [List.take_length] at this
      · intro pe hpe
        rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
        rcases hpe with h1 | rfl
        · exact hAckCnt.2 pe h1
        · trivial
    · intro pe hpe
      rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hEvs pe h1
      · refine ⟨agreedOk_snoc_closed _ _ p t .abort a hAg, hne,
          fun h => absurd h (by simp [hnrst]),
          fun _ => ⟨t, rfl⟩,
          fun h1 h2 => False.elim (hnla ⟨h1, h2⟩),
          fun h1 h2 => False.elim (hntw ⟨h1, h2⟩),
          hclose_ok⟩
  refine ⟨hvt, owedReplies_snoc_closed a p t .abort, pendingAbort_snoc_closed a p t .abort, ?_, ?_⟩
  · intro i r hi hna
    have hilt := lt_of_getElem?_snoc_ne hi (by simp)
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le p _ (by omega)] at hna
    rcases hno_missed i r hi hna with ⟨k, tx, hik, hk, hkt, hacks⟩ | hlt_t
    · have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact Or.inl ⟨k, tx, hik, by rwa [getElem?_snoc_lt hklt], hkt, by rwa [take_snoc_le p _ (by omega)]⟩
    · refine Or.inr ⟨p.length, .closed t .abort, hilt, by simp, hlt_t, ?_⟩
      have htk : (p ++ [Event.closed t .abort]).take (p.length + 1) = p ++ [Event.closed t .abort] :=
        List.take_of_length_le (by simp)
      rw [htk]
      exact ended_snoc_closed p t .abort
  · intro _; exact ended_snoc_closed p t .abort

/-! ## Unified snoc theorem for `.reclaimed t` and `.wire (.closed t .abort)` -/

private theorem lt_of_inResponse {M : Type} {tr : List (Entry M)} {j i : Nat}
    (h : inResponse tr j i = true) : j < i := by
  unfold inResponse at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- Unified preservation of `EndpointTraceUntimed` and `NoPendingEndpointObligations`
when appending `e` where `e = Entry.reclaimed t` OR `e = Entry.wire (.closed t .abort)`. -/
theorem endpointTraceUntimed_and_noPending_snoc_reclaim_or_abort
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (e : Entry M)
    (he_kind : e = .reclaimed t ∨ e = .wire (.closed t .abort))
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [e])))
    (habort_close : e = .wire (.closed t .abort) →
      ∃ j_recl < tr.length, tr[j_recl]? = some (.reclaimed t) ∧
        ∀ i t0 ie, j_recl < i → tr[i]? ≠ some (.icmp t0 ie)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [e]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [e]) reopened := by
  let tr' : List (Entry M) := tr ++ [e]
  have he_time : e.time = t := by rcases he_kind with rfl | rfl <;> rfl
  have hnr : e.isReaction = false := by rcases he_kind with rfl | rfl <;> rfl
  have htxs_eq : txs (proj tr') = txs (proj tr) := by
    rcases he_kind with rfl | rfl
    · rw [proj_snoc_reclaimed]
    · rw [proj_snoc_closed, txs_snoc_closed]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by
    rcases he_kind with rfl | rfl
    · rw [proj_snoc_reclaimed]
    · rw [proj_snoc_closed, rxs_snoc_closed]
  have hne_sent : ∀ x m, e ≠ .sent x m := by rcases he_kind with rfl | rfl <;> (intro _ _; simp)
  have hne_recv : ∀ x m, e ≠ .received x m := by rcases he_kind with rfl | rfl <;> (intro _ _; simp)
  have hne_user : ∀ t0 c, e ≠ .user t0 c := by rcases he_kind with rfl | rfl <;> (intro _ _; simp)
  have hne_ref : ∀ t0 c er, e ≠ .refused t0 c er := by rcases he_kind with rfl | rfl <;> (intro _ _ _; simp)
  have hne_tim : ∀ t0, e ≠ .timerExpired t0 := by rcases he_kind with rfl | rfl <;> (intro _; simp)
  have hne_rtt : ∀ t0 r, e ≠ .rtt t0 r := by rcases he_kind with rfl | rfl <;> (intro _ _; simp)
  have hne_cong : ∀ t0 c, e ≠ .congestion t0 c := by rcases he_kind with rfl | rfl <;> (intro _ _; simp)
  have hne_cwnd : ∀ t0, e ≠ .wire (.cwndReduced t0) := by rcases he_kind with rfl | rfl <;> (intro _; simp)
  have hne_rep : ∀ t0 r, e ≠ .report t0 r := by rcases he_kind with rfl | rfl <;> (intro _ _; simp)
  have hne_icmp : ∀ t0 ie, e ≠ .icmp t0 ie := by rcases he_kind with rfl | rfl <;> (intro _ _; simp)
  have hne_pmtu : ∀ t0 limit, e ≠ .wire (.pathMtuReduced t0 limit) := by
    rcases he_kind with rfl | rfl <;> (intro _ _; simp)
  have hne_loss : ∀ t0 y, e ≠ .lossDetected t0 y := by rcases he_kind with rfl | rfl <;> (intro _ _; simp)
  have hne_cl_to : ∀ t0 c, (c = .timeout ∨ c = .toListenTimeout) → e ≠ .wire (.closed t0 c) := by
    rcases he_kind with rfl | rfl <;> (intro _ _ hc; rcases hc with rfl | rfl <;> simp)
  have hne_cl_fin : ∀ t0 c, (c = .finished ∨ c = .timeWaitDone) → e ≠ .wire (.closed t0 c) := by
    rcases he_kind with rfl | rfl <;> (intro _ _ hc; rcases hc with rfl | rfl <;> simp)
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
  constructor
  · refine ⟨?_, ?_, hCfgV, hTsEq, hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact hShape x h
      · rcases he_kind with rfl | rfl <;> trivial
    -- EntryTimesOk
    · intro i j hij x y hx hy
      have hjlt : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hy).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq
        have hy' : y = e := Option.some.inj (by simpa [tr'] using hy.symm)
        subst hy'
        rw [getElem?_snoc_lt (by omega)] at hx
        rw [he_time]; exact ht x (List.mem_of_getElem? hx)
      · rw [getElem?_snoc_lt (by omega)] at hx
        rw [getElem?_snoc_lt (by omega)] at hy
        exact hTimes i j hij x y hx hy
    -- RttClearOk, RetransmitTimingOk
    · exact forall_prefixes_snoc hRttClear (by rcases he_kind with rfl | rfl <;> trivial)
    · exact forall_prefixes_snoc hRetxTim (by rcases he_kind with rfl | rfl <;> trivial)
    -- TimeoutResendOk
    · intro i j t0 hij hi hne
      dsimp only
      intro x m hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hne hsack
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hlt
      rw [take_snoc_le tr e (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_snoc_lt (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne x m hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne hk (hne_rtt tk r).symm
      rw [getElem?_snoc_lt hklt] at hk
      obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hsrc⟩ := hRttSamp k tk r hk
      refine ⟨j, x, m, hjk, by rwa [take_snoc_le tr e (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], ?_⟩
      rcases hsrc with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts_on, ts_i, ts_s, ts_n, hts_lt, hts_at, hts_r, hts_ts⟩
      · left
        refine ⟨i, s, n, hij, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], hr, ?_⟩
        rw [take_snoc_le tr e (by omega)]; exact honce
      · right
        exact ⟨by rwa [take_snoc_le tr e (by omega)], ts_i, ts_s, ts_n, hts_lt,
          by rwa [getElem?_snoc_lt (by omega)], hts_r, hts_ts⟩
    -- RttPerRttOk
    · intro i j s n x m hij _ hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss honce
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
    -- R1Ok
    · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent z n).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss1
      rw [take_snoc_le tr e (by omega)] at hss2 hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
          streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
        fun k hik hkj w o hk hsw =>
          hmid k hik hkj w o (by rwa [getElem?_snoc_lt (by omega)])
            (by rwa [take_snoc_le tr e (by omega)])
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_snoc_lt (by omega)]⟩, fun hron => ?_⟩
      rw [take_snoc_le tr e (by omega)] at hron
      obtain ⟨k2, t2, h2s, h2r, hk2⟩ := hrep hron
      have hk2lt : k2 < tr.length := by have := h2s.1; omega
      refine ⟨k2, t2, ⟨h2s.1, ?_, ?_⟩, by rw [take_snoc_le tr e (by omega : k2 ≤ tr.length)]; exact h2r,
        by rwa [getElem?_snoc_lt hk2lt]⟩
      · intro l hkl hlj
        rw [take_snoc_le tr e (by omega : l ≤ tr.length),
          take_snoc_le tr e (by omega : j ≤ tr.length)]
        exact h2s.2.1 l hkl hlj
      · intro l r m hkl hlj hl ha hp
        rw [getElem?_snoc_lt (by omega)] at hl
        rw [take_snoc_le tr e (by omega : l ≤ tr.length),
          take_snoc_le tr e (by omega : l + 1 ≤ tr.length)]
        exact h2s.2.2 l r m hkl hlj hl ha hp
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent z n).symm
        rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hpo, hk⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], Or.inl (by rwa [getElem?_snoc_lt hklt])⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
            Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
              by rwa [getElem?_snoc_lt hklt]⟩⟩
    -- TimeoutCloseOk
    · intro i ti c hc hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_to ti c hc).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)]
      rcases hTimClose i ti c hc hi with
        ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
      · have hjlt : j < i := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], ?_⟩
        rw [take_snoc_le tr e (by omega)]
        exact ⟨hpa, heo, hr2, hreach, hsyn⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    -- KeepAliveOk
    · exact forall_prefixes_snoc hKeepAlive (by rcases he_kind with rfl | rfl <;> trivial)
    -- CongestionRecordsOk
    · refine ⟨forall_prefixes_snoc hCongRec.1 (by rcases he_kind with rfl | rfl <;> trivial),
        fun i ti hi hest hcs heo j x m hij hj hss hdata => ?_,
        fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
        fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hcs heo
        rw [take_snoc_le tr e (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
          hCongRec.2.1 i ti hi hest hcs heo j x m hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hcwnd,
          fun hnr0 => by rw [take_snoc_le tr e (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hacks hrec hlep hpc
        rw [take_snoc_le tr e (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
          hCongRec.2.2.1 i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hle⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi
        rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hpc hss
        rw [take_snoc_le tr e (by omega : i + 1 ≤ tr.length)] at hcap
        obtain ⟨k, tk, cv, hik, hkj, hk⟩ :=
          hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    -- CaPerRttOk
    · intro i j s n x m hij hi hj hss hout
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hre_eq := reactionEnd_snoc_nonReaction tr e hnr hjlt
      have hre_le := reactionEnd_le_length tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      dsimp only
      rw [hre_eq, maxSmssInRange_snoc_lt tr e hhi_lt]
      simp only [tr', List.length_append, List.length_singleton]
      rw [range_filter_snoc (by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x m hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
    -- CwndBoundOk
    · exact forall_prefixes_snoc hCwndBnd (by rcases he_kind with rfl | rfl <;> trivial)
    -- EceTimerOk
    · refine ⟨fun i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hmay hred hcv
        rw [take_snoc_le tr e (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [rtoAtReaction_snoc_nonReaction cfg.rto a tr e hnr hilt]⟩
      · have hklt := lt_of_getElem?_snoc_ne hk (hne_tim tk).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
        rw [take_snoc_le tr e (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with | .timerExpired _ => False | _ => True) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
        rw [rtoAtReaction_snoc_nonReaction cfg.rto a tr e hnr hilt]
        exact hEceTim.2 i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    -- EcnResponseOk
    · intro i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hest hmay hcv hred
      rw [take_snoc_le tr e (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hcv hrec hect
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hect
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hmay hect hcv hred
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cwnd ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr e (by omega)], hlt, by rwa [take_snoc_le tr e (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rwa [getElem?_snoc_lt (by omega)], h1, h2,
            by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i x m hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_fin ti cl hfin).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    -- UrgentReportOk
    · intro i x m hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hn⟩
    -- SendUrgentOk
    · exact forall_prefixes_snoc hSendUrg (by rcases he_kind with rfl | rfl <;> trivial)
    -- WindowUpdateBackedOk
    · intro i x m hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_snoc_ne hi (hne_sent x m).symm
      have hjlt : j < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hba hwu hall ⊢
      rw [take_snoc_le tr e (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt (by omega)])
      exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    -- UserCallsStateOk
    · exact forall_prefixes_snoc hUserState (by rcases he_kind with rfl | rfl <;> trivial)
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti ci).symm
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h
            · exact hs x m h
            · exact absurd h.symm (hne_sent x m)
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h
            · exact hr x m h
            · exact absurd h.symm (hne_recv x m)
        · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
          rw [getElem?_snoc_lt hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_snoc_lt hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    -- PushOk
    · intro hnf; exact forall_prefixes_snoc (hPush hnf) (by rcases he_kind with rfl | rfl <;> trivial)
    -- IcmpOk and IcmpPathMtuOk
    · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩, ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_rep ti _).symm
        rw [getElem?_snoc_lt hilt] at hi
        exact hIcmp.1 i ti ci hi
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
        rw [getElem?_snoc_lt hilt] at hi
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [take_snoc_le tr e (by omega)] at hinf hron
          have hi1 : i + 1 < tr.length := hNoIcmp i ti ie hi hsoft hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [getElem?_snoc_lt hi1]⟩
        · refine ⟨fun x m hk hrst => ?_, fun tk hk => ?_⟩
          · have hklt := lt_of_getElem?_snoc_ne hk (hne_sent x m).symm
            have hi1 : i + 1 < tr.length := by omega
            rw [getElem?_snoc_lt hklt] at hk
            rw [take_snoc_le tr e (by omega)]
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 x m hk hrst
          · by_cases hklt : k < tr.length
            · have hi1 : i + 1 < tr.length := by omega
              rw [getElem?_snoc_lt hklt] at hk
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
            · have hkeq : k = tr.length := by
                have := (List.getElem?_eq_some_iff.mp hk).1; simp [tr'] at this; omega
              subst hkeq
              rcases he_kind with rfl | rfl
              · simp [tr'] at hk
              · obtain ⟨j_recl, hrecl_lt, hrecl_at, hno_icmp_after⟩ := habort_close rfl
                have hi_lt_recl : i < j_recl := by
                  by_contra hge
                  by_cases heq : i = j_recl
                  · subst heq; rw [hrecl_at] at hi; cases hi
                  · exact hno_icmp_after i ti ie (by omega) hi
                obtain ⟨t', r, hrep_j⟩ := hrep j_recl hi_lt_recl hrecl_lt
                rw [getElem?_snoc_lt hrecl_lt, hrecl_at] at hrep_j
                cases hrep_j
      · exact hIcmpPmtu.append_neutral [e]
          (fun i ti ie => by cases i <;> simp [hne_icmp, Ne.symm])
          (fun i ti lim => by cases i <;> simp [hne_pmtu, Ne.symm])
    -- IpFieldsOk
    · exact forall_prefixes_snoc hIpFields (by rcases he_kind with rfl | rfl <;> trivial)
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hr => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
          by rwa [getElem?_snoc_lt hklt], hle⟩
      · exact recoveryRoundOk_snoc_nonSend hLossRec.2.1 hne_sent
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
          by rwa [getElem?_snoc_lt hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        have hklt := lt_of_getElem?_snoc_ne hk (hne_cong tk cv).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
        rw [take_snoc_le tr e (by omega)] at hrep
        rw [take_snoc_le tr e (by omega)] at hcub hpc
        rw [reactionEnd_snoc_nonReaction tr e hnr hilt] at hrek
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ j →
                 ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hjk e' hj
          have hm := hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hre pc' hpc'
            exact hm (by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt]) pc'
              (by rwa [take_snoc_le tr e (by omega)])
          | _ => exact hm
        exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x' m').symm
        have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        have hi'lt : i' < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hi'lt] at hi'; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hrep
        rw [take_snoc_le tr e (by omega)] at hss
        rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
        have hre_eq := reactionEnd_snoc_nonReaction tr e hnr hjlt
        have hre_le := reactionEnd_le_length tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre_eq] at hmid ⊢
        rw [maxSmssInRange_snoc_lt tr e hhi_lt]
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc (by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have hm := hmid k hik hkh e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hre pc' hpc'
            exact hm (by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt]) pc'
              (by rwa [take_snoc_le tr e (by omega)])
          | _ => exact hm
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
          by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_sent s n).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hss hep hr
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc (by rcases he_kind with rfl | rfl <;> simp)]
        refine le_trans (le_of_eq (congrArg List.length ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hr)
        apply List.filter_congr
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp hk
        rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
    -- LocalAddressOk
    · intro i j x m hij hj
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt hilt] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_snoc_lt hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro x m hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | h
      · exact hRetRoute x m h
      · exact absurd h.symm (hne_recv x m)
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact forall_prefixes_snoc hSendData (by rcases he_kind with rfl | rfl <;> trivial)
    · exact forall_prefixes_snoc hSendAfter (by rcases he_kind with rfl | rfl <;> trivial)
    · exact forall_prefixes_snoc hFinAfter (by rcases he_kind with rfl | rfl <;> trivial)
    · exact forall_prefixes_snoc hAbortCall (fun _ => by rcases he_kind with rfl | rfl <;> trivial)
    · exact forall_prefixes_snoc hRecvData (by rcases he_kind with rfl | rfl <;> trivial)
    -- AbortCloseOk
    · intro i ti hi
      by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi
        rcases hAbortClose i ti hi with
          ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
          ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
        · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩
        · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [getElem?_snoc_lt (by omega)], hrec,
            by rw [htxs_eq]; exact ht1, by rw [hrxs_eq]; exact hr1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [getElem?_snoc_lt (by omega)], hhard,
            by rwa [take_snoc_le tr e (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩))))
        · have hjl := TcpProtoSpec.lt_of_inResponse hji
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
            by rw [TcpProtoSpec.inResponse_append tr [e] j i (by omega)]; exact hji, xr, mr,
            by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩))))
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        rcases he_kind with rfl | rfl
        · simp [tr'] at hi
        · obtain ⟨j_recl, hrecl_lt, hrecl_at, -⟩ := habort_close rfl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j_recl, hrecl_lt, t, by rwa [getElem?_snoc_lt hrecl_lt]⟩))))
    -- RefusedOk
    · exact forall_prefixes_snoc hRefused (by rcases he_kind with rfl | rfl <;> trivial)
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by rcases he_kind with rfl | rfl <;> simp)
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    -- LossDetectedOk, SynRequiresOpenOk
    · exact forall_prefixes_snoc hLossDet (by rcases he_kind with rfl | rfl <;> trivial)
    · exact forall_prefixes_snoc hSynReq (by rcases he_kind with rfl | rfl <;> trivial)
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hexp
        have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt],
            fun j hij hjk x m => by rw [getElem?_snoc_lt (by omega)]; exact hns j hij hjk x m⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_to ti .timeout (Or.inl rfl)).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
        · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩
    -- ReportSoundOk
    · intro i ti r hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_rep ti r).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hrs := hRepSound i ti r hi
      cases r with
      | closedNormally =>
        obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tc, cl, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hfin⟩
      | aborted =>
        rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
          ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], hact⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)))
      | refused =>
        obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | closing =>
        obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
      | urgent n =>
        obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
        exact ⟨j, x, m, hji, by rwa [reactionEnd_snoc_nonReaction tr e hnr (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          uOff, by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      | icmp ipv6 typ code =>
        obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, t0, ie, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], h1, h2, h3, h4,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | excessiveRetransmission =>
        rw [take_snoc_le tr e (by omega)]; exact hrs
      | userTimeout =>
        rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, te, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
    -- TimestampOfferOk
    · exact timestampOfferOk_snoc (fun x m h => absurd h (hne_sent x m))
        (fun x m h => absurd h (hne_recv x m)) hTsOffer
    · exact hChallenge.snoc_nonReceive hne_recv
    · exact hIsn.snoc_nonSend hne_sent
  -- NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x m hi hact
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      have := hNoReset i x m hi hact
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_fin ti cl hfin).symm
      rw [getElem?_snoc_lt hilt] at hi
      have := hNoClosed i ti cl hi hfin
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i x m hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hinf hron
      have := hNoIcmp i ti ie hi hsoft hinf hron
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [tr', List.length_append, List.length_singleton]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · intro i x m hi hrep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n x m hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss honce
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      have := hNoUtExp i ti hi hexp
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_to ti .timeout (Or.inl rfl)).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩

/-- Appending `.reclaimed t` preserves `EndpointTraceUntimed` and `NoPendingEndpointObligations`. -/
theorem endpointTraceUntimed_and_noPending_snoc_reclaimed
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [Entry.reclaimed t]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [Entry.reclaimed t]) reopened :=
  endpointTraceUntimed_and_noPending_snoc_reclaim_or_abort cfgOf secret net tolPpm cfg a tr reopened t
    (.reclaimed t) (Or.inl rfl) htr hno ht
    (by rw [proj_snoc_reclaimed]; exact htr.2.2.2.2.1)
    (fun h => by cases h)

/-- Appending `.wire (.closed t .abort)` after `.reclaimed t` finishes any live trace! -/
theorem endpointFinished_snoc_closed_abort
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (j_recl : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (hackd : AckDeadlinesOk a (proj tr))
    (ht : ∀ e ∈ tr, e.time ≤ t)
    (hrecl_lt : j_recl < tr.length)
    (hrecl_at : tr[j_recl]? = some (.reclaimed t))
    (hno_icmp_after : ∀ i t0 ie, j_recl < i → tr[i]? ≠ some (.icmp t0 ie))
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hclose_ok : abortMayRst a (proj tr) = true → pendingAbort a (proj tr) = true)
    (hnla : ¬ (lastAck a (proj tr) = true ∧ ourFinAcked a (proj tr) = true))
    (hntw : ¬ (timeWait a (proj tr) = true ∧ twAnchor a (proj tr) + 2 * mslMs ≤ t))
    (hno_missed : ∀ i r, (proj tr)[i]? = some (.received r) → needsAck a ((proj tr).take i) r = true →
      (∃ k tx, i < k ∧ (proj tr)[k]? = some (.sent tx) ∧ tx.t < r.t + ackDelayMs ∧
        acksRx a ((proj tr).take i) r tx = true) ∨
      t < r.t + ackDelayMs) :
    EndpointFinished cfgOf secret net tolPpm cfg a (tr ++ [Entry.wire (.closed t .abort)]) reopened := by
  have hvft : ValidFinishedTrace cfgOf secret net tolPpm a (proj (tr ++ [Entry.wire (.closed t .abort)])) := by
    rw [proj_snoc_closed]
    exact validFinishedTrace_snoc_closed_abort cfgOf secret net tolPpm a (proj tr) t
      htr.2.2.2.2.1 hackd (entry_time_le_of_proj ht) hne hnrst hclose_ok hnla hntw hno_missed
  have hvu : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [Entry.wire (.closed t .abort)])) :=
    ((validTrace_iff_untimed_and_ackDeadlines _ _ _ _ _ _).mp hvft.1).1
  have hstep := endpointTraceUntimed_and_noPending_snoc_reclaim_or_abort
    cfgOf secret net tolPpm cfg a tr reopened t (.wire (.closed t .abort)) (Or.inr rfl)
    htr hno ht hvu (fun _ => ⟨j_recl, hrecl_lt, hrecl_at, hno_icmp_after⟩)
  have hEp : EndpointTrace cfgOf secret net tolPpm cfg a (tr ++ [Entry.wire (.closed t .abort)]) reopened :=
    (endpointTrace_iff_untimed_and_ackDeadlines _ _ _ _ _ _ _ _).mpr
      ⟨hstep.1, ((validTrace_iff_untimed_and_ackDeadlines _ _ _ _ _ _).mp hvft.1).2⟩
  have hend' : ended (proj (tr ++ [Entry.wire (.closed t .abort)])) = true := by
    rw [proj_snoc_closed]; exact ended_snoc_closed (proj tr) t .abort
  exact ⟨hEp, hvft, hstep.2, fun _ => Or.inr hend', fun _ => hend',
    fun _ _ _ _ _ => Or.inr (Or.inr hend'), fun _ _ _ _ _ _ _ => Or.inr hend'⟩

/-- Corollary for any live trace with `abortMayRst = false` (`Listen`, `SynSent`,
`Closing`, `LastAck` before FIN acked, `TimeWait` before 2 MSL): appending
`[.reclaimed t, .wire (.closed t .abort)]` finishes it cleanly! -/
theorem endpointFinished_snoc_reclaimed_closed_abort
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (hackd : AckDeadlinesOk a (proj tr))
    (ht : ∀ e ∈ tr, e.time ≤ t)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hno_rst : abortMayRst a (proj tr) = false)
    (hnla : ¬ (lastAck a (proj tr) = true ∧ ourFinAcked a (proj tr) = true))
    (hntw : ¬ (timeWait a (proj tr) = true ∧ twAnchor a (proj tr) + 2 * mslMs ≤ t))
    (hno_missed : ∀ i r, (proj tr)[i]? = some (.received r) → needsAck a ((proj tr).take i) r = true →
      (∃ k tx, i < k ∧ (proj tr)[k]? = some (.sent tx) ∧ tx.t < r.t + ackDelayMs ∧
        acksRx a ((proj tr).take i) r tx = true) ∨
      t < r.t + ackDelayMs) :
    EndpointFinished cfgOf secret net tolPpm cfg a
      (tr ++ [Entry.reclaimed t, Entry.wire (.closed t .abort)]) reopened := by
  have h1 := endpointTraceUntimed_and_noPending_snoc_reclaimed cfgOf secret net tolPpm cfg a tr reopened t htr hno ht
  have heq : tr ++ [Entry.reclaimed t, Entry.wire (.closed t .abort)] =
      (tr ++ [Entry.reclaimed t]) ++ [Entry.wire (.closed t .abort)] := by simp
  rw [heq]
  apply endpointFinished_snoc_closed_abort cfgOf secret net tolPpm cfg a
    (tr ++ [Entry.reclaimed t]) reopened t tr.length h1.1 h1.2
  · rw [proj_snoc_reclaimed]; exact hackd
  · intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact ht x h
    · exact Nat.le_refl _
  · simp
  · simp
  · intro i t0 ie hgt hi
    have := (List.getElem?_eq_some_iff.mp hi).1
    simp at this; omega
  · rw [proj_snoc_reclaimed]; exact hne
  · rw [proj_snoc_reclaimed]; exact hnrst
  · rw [proj_snoc_reclaimed]; intro h; exact absurd h (by simp [hno_rst])
  · rw [proj_snoc_reclaimed]; exact hnla
  · rw [proj_snoc_reclaimed]; exact hntw
  · rw [proj_snoc_reclaimed]; exact hno_missed

end TcpLayerTopHandshakeReclaim
