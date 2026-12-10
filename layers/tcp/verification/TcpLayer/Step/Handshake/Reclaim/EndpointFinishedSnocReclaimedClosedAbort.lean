import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpHost
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Reclaim.EndpointTraceUntimedAndNoPendingSnocReclaimOrAbort
import TcpLayer.Lemmas.Handshake.Reclaim.EndpointTraceUntimedAndNoPendingSnocReclaimed
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeReclaim

theorem receiveState_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (c : CloseCause) :
    receiveState a (p ++ [.closed t c]) = receiveState a p := by
  unfold receiveState
  rw [withPrefix_snoc, List.foldl_append]
  rfl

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
    · intro hag hany
      rw [txs_snoc_closed] at hany
      have h1 := hTsClk hag hany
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

/-- Appending `.wire (.closed t .abort)` after `.reclaimed t` finishes any live trace! -/
theorem endpointFinished_snoc_closed_abort {cookie : Bool}    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (j_recl : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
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
    EndpointFinished cfgOf secret net tolPpm cfg a (tr ++ [Entry.wire (.closed t .abort)]) reopened (cookie := cookie) := by
  have hvft : ValidFinishedTrace cfgOf secret net tolPpm a (proj (tr ++ [Entry.wire (.closed t .abort)])) := by
    rw [proj_snoc_closed]
    exact validFinishedTrace_snoc_closed_abort cfgOf secret net tolPpm a (proj tr) t
      htr.2.2.2.2.1 hackd (entry_time_le_of_proj ht) hne hnrst hclose_ok hnla hntw hno_missed
  have hvu : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [Entry.wire (.closed t .abort)])) :=
    ((validTrace_iff_untimed_and_ackDeadlines _ _ _ _ _ _).mp hvft.1).1
  have hstep := endpointTraceUntimed_and_noPending_snoc_reclaim_or_abort
    cfgOf secret net tolPpm cfg a tr reopened t (.wire (.closed t .abort)) (Or.inr rfl)
    htr hno ht hvu (fun _ => ⟨j_recl, hrecl_lt, hrecl_at, hno_icmp_after⟩)
  have hEp : EndpointTrace cfgOf secret net tolPpm cfg a (tr ++ [Entry.wire (.closed t .abort)]) reopened
      (cookie := cookie) :=
    (endpointTrace_iff_untimed_and_ackDeadlines _ _ _ _ _ _ _ _ _ _ cookie).mpr
      ⟨hstep.1, ((validTrace_iff_untimed_and_ackDeadlines _ _ _ _ _ _).mp hvft.1).2⟩
  have hend' : ended (proj (tr ++ [Entry.wire (.closed t .abort)])) = true := by
    rw [proj_snoc_closed]; exact ended_snoc_closed (proj tr) t .abort
  exact ⟨hEp, hvft, hstep.2, fun _ => Or.inr hend', fun _ => hend',
    fun _ _ _ _ _ => Or.inr (Or.inr hend'), fun _ _ _ _ _ _ _ => Or.inr hend'⟩

/-- Corollary for any live trace with `abortMayRst = false` (`Listen`, `SynSent`,
`Closing`, `LastAck` before FIN acked, `TimeWait` before 2 MSL): appending
`[.reclaimed t, .wire (.closed t .abort)]` finishes it cleanly! -/
theorem endpointFinished_snoc_reclaimed_closed_abort {cookie : Bool}    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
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
      (tr ++ [Entry.reclaimed t, Entry.wire (.closed t .abort)]) reopened (cookie := cookie) := by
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
