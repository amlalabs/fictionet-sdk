import RfcFormTcpHost
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpLayerTopInv
import TcpLayerTopHandshakeReclaim
import TcpLayerTopHandshakeHostLog
import TcpProtoSpec.Progress
import TcpLayerTopRecoverableExtend
import TcpLayerTopRecoverableAbortSeg

/-! # TcpLayerTopRecoverable: endpoint finishing: EndpointTraceUntimed and no pending obligations after a normal close, a report or an abort RST (one module: they share private helpers) -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

section EndpointFinish
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

private theorem lt_of_inResponse {M : Type} {tr : List (Entry M)} {j i : Nat}
    (h : inResponse tr j i = true) : j < i := by
  unfold inResponse at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem inResponse_next {M : Type} (tr : List (Entry M)) (i : Nat) :
    inResponse tr i (i + 1) = true := by
  unfold inResponse
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨Nat.lt_succ_self _, fun k hk => by simp; omega⟩
variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

theorem ackDeferredBelow_append_right {l extra : List (HostCalls.CallsEv Message)} {nm : Nat} {r : Rx}
    (h : HostCalls.AckDeferredBelow l nm r) :
    HostCalls.AckDeferredBelow (l ++ extra) nm r := by
  obtain ⟨t_def, hmem, h1, h2⟩ := h
  exact ⟨t_def, List.mem_append_left _ hmem, h1, h2⟩

theorem ackDeadlinesOkCalls_append_right {l extra : List (HostCalls.CallsEv Message)} {nm : Nat}
    {a : Agreed} {p : List Event}
    (h : HostCalls.AckDeadlinesOkCalls l nm a p) :
    HostCalls.AckDeadlinesOkCalls (l ++ extra) nm a p := by
  intro i j r hij hi hna hge
  rcases h i j r hij hi hna hge with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (ackDeferredBelow_append_right h2)

theorem finishedAckOkCalls_append_right {l extra : List (HostCalls.CallsEv Message)} {nm : Nat}
    {a : Agreed} {p : List Event}
    (h : HostCalls.FinishedAckOkCalls l nm a p) :
    HostCalls.FinishedAckOkCalls (l ++ extra) nm a p := by
  intro i r hi hna
  rcases h i r hi hna with ⟨k, tx, hik, hk, htime, hacks⟩ | ⟨k, e, hik, hk, htime, hend⟩
  · exact Or.inl ⟨k, tx, hik, hk, htime.imp id ackDeferredBelow_append_right, hacks⟩
  · exact Or.inr ⟨k, e, hik, hk, htime.imp id ackDeferredBelow_append_right, hend⟩

/-- Appending `.closed t cause` preserves `ValidTraceUntimed` for ANY `CloseCause`
satisfying `CloseOk` (and `EventOk`'s forced-close checks). -/
theorem validTraceUntimed_snoc_closed (net : Network) (a : Agreed) (p : List Event)
    (t : Nat) (cause : CloseCause)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hpa : pendingAbort a p = true → cause = .abort)
    (hla : lastAck a p = true → ourFinAcked a p = true → cause = .finished)
    (htw : timeWait a p = true → twAnchor a p + 2 * mslMs ≤ t → cause = .timeWaitDone)
    (hclose : CloseOk a p t cause) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.closed t cause]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    rw [List.filterMap_append]
    simpa using hPorts
  · intro cap hc; rw [sndState_snoc_closed]; exact hCap cap hc
  · exact timesOk_snoc p (.closed t cause) hTimes ht
  · intro hag hany
    rw [txs_snoc_closed] at hany
    have h1 := hTsClk hag hany
    have hfn : bytesSent (p ++ [.closed t cause]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_closed p t cause t0
    rw [hfn]; exact h1
  · intro hne_syn
    rw [ourSyns_snoc_closed] at hne_syn
    exact hIsn hne_syn
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [take_snoc_le p _ hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.closed t cause]).take n = p ++ [Event.closed t cause] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_closed, rxs_snoc_closed]
        have := hAckCnt.1 p.length
        rwa [List.take_length] at this
    · intro pe hpe
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · trivial
  · intro pe hpe
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · refine ⟨agreedOk_snoc_closed _ _ p t cause a hAg, hne,
        fun h => absurd h (by simp [hnrst]),
        fun h => ⟨t, by rw [hpa h]⟩,
        fun h1 h2 => ⟨t, by rw [hla h1 h2]⟩,
        fun h1 h2 => ⟨t, by rw [htw h1 h2]⟩,
        hclose⟩

theorem ackDeadlinesOkCalls_and_finishedAck_snoc_closed
    {l : List (HostCalls.CallsEv Message)} {nm : Nat} {a : Agreed} {p : List Event}
    {t : Nat} {cause : CloseCause}
    (hackd : HostCalls.AckDeadlinesOkCalls l nm a p)
    (hno_missed : ∀ i r, p[i]? = some (.received r) → needsAck a (p.take i) r = true →
      (∃ k tx, i < k ∧ p[k]? = some (.sent tx) ∧
        (tx.t < r.t + ackDelayMs ∨ HostCalls.AckDeferredBelow l nm r) ∧
        acksRx a (p.take i) r tx = true) ∨
      t < r.t + ackDelayMs ∨ HostCalls.AckDeferredBelow l nm r) :
    HostCalls.AckDeadlinesOkCalls l nm a (p ++ [.closed t cause]) ∧
    HostCalls.FinishedAckOkCalls l nm a (p ++ [.closed t cause]) := by
  constructor
  · intro i j r hij hi hna ⟨e, hj, hle⟩
    have hjlt : j < p.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
    have hilt : i < p.length := by omega
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le p _ (by omega)] at hna
    by_cases hjeq : j = p.length
    · subst hjeq
      have he' : e = .closed t cause := Option.some.inj (by simpa using hj.symm)
      subst he'
      rcases hno_missed i r hi hna with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
      · rcases htime with hkt | hdef
        · have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact Or.inl ⟨k, tx, hik, hklt, by rwa [getElem?_snoc_lt hklt], hkt,
            by rwa [take_snoc_le p _ (by omega)]⟩
        · exact Or.inr hdef
      · exact False.elim (by simp [Event.time] at hle; omega)
      · exact Or.inr hdef
    · have hj' : j < p.length := by omega
      rw [getElem?_snoc_lt hj'] at hj
      rcases hackd i j r hij hi hna ⟨e, hj, hle⟩ with ⟨k, tx, hik, hkj, hk, hkt, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hkt,
          by rwa [take_snoc_le p _ (by omega)]⟩
      · exact Or.inr hdef
  · intro i r hi hna
    have hilt := lt_of_getElem?_snoc_ne hi (by simp)
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le p _ (by omega)] at hna
    rcases hno_missed i r hi hna with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
    · have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact Or.inl ⟨k, tx, hik, by rwa [getElem?_snoc_lt hklt], htime,
        by rwa [take_snoc_le p _ (by omega)]⟩
    · refine Or.inr ⟨p.length, .closed t cause, hilt, by simp, Or.inl hlt_t, ?_⟩
      rw [List.take_of_length_le (by simp)]
      exact ended_snoc_closed p t cause
    · refine Or.inr ⟨p.length, .closed t cause, hilt, by simp, Or.inr hdef, ?_⟩
      rw [List.take_of_length_le (by simp)]
      exact ended_snoc_closed p t cause

/-- Appending `.wire (.closed t cause)` for `cause = .finished ∨ cause = .timeWaitDone`
preserves `EndpointTraceUntimed` (and leaves only the single `hNoClosed` obligation
at `tr.length`, immediately discharged by `.report t .closedNormally`). -/
theorem endpointTraceUntimed_snoc_closed_normal
    (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (t : Nat) (cause : CloseCause) (hc : cause = .finished ∨ cause = .timeWaitDone)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (hno_abort : tr.any Entry.abortCall = false)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.wire (.closed t cause)]))) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t cause)]) reopened := by
  let e : Entry Message := .wire (.closed t cause)
  let tr' := tr ++ [e]
  have hnr : e.isReaction = false := rfl
  have htxs_eq : txs (proj tr') = txs (proj tr) := by
    rw [proj_snoc_closed, txs_snoc_closed]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by
    rw [proj_snoc_closed, rxs_snoc_closed]
  have hne_abort : ∀ t0, e ≠ .wire (.closed t0 .abort) := by
    intro t0 h0; rcases hc with rfl | rfl <;> simp [e] at h0
  have hne_to : ∀ t0 c, (c = .timeout ∨ c = .toListenTimeout) → e ≠ .wire (.closed t0 c) := by
    intro t0 c hct h0; rcases hc with rfl | rfl <;> (rcases hct with rfl | rfl <;> simp [e] at h0)
  have hne_uc : ∀ t0, e ≠ .wire (.closed t0 .userClose) := by
    intro t0 h0; rcases hc with rfl | rfl <;> simp [e] at h0
  have hne_cwnd : ∀ t0, e ≠ .wire (.cwndReduced t0) := by
    intro t0 h0; simp [e] at h0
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
  refine ⟨?_, ?_, hCfgV, hTsEq, hvalid',
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact hShape x h
    · trivial
  · intro i j hij x y hx hy
    have hjlt : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hy).1; simpa [tr'] using this
    by_cases hjeq : j = tr.length
    · subst hjeq
      have hy' : y = e := Option.some.inj (by simpa [tr'] using hy.symm)
      subst hy'
      rw [getElem?_snoc_lt (by omega)] at hx
      exact ht x (List.mem_of_getElem? hx)
    · rw [getElem?_snoc_lt (by omega)] at hx
      rw [getElem?_snoc_lt (by omega)] at hy
      exact hTimes i j hij x y hx hy
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hRttClear pe h; trivial
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hRetxTim pe h; trivial
  · intro i j t0 hij hi hne; dsimp only; intro x m hj hsack hmid hlt hdata hretx z hz
    have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
    rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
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
  · intro k tk r hk
    have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
    rw [getElem?_snoc_lt hklt] at hk
    obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
    refine ⟨j, x, m, hjk, by rwa [take_snoc_le tr e (by omega)],
      by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], ?_⟩
    rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
    · exact Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], hr,
        by rwa [take_snoc_le tr e (by omega)]⟩
    · exact Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], hticks⟩
  · intro i j s n x m hij _ hi hj hss honce hout hsampling
    have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
    rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hss honce
    rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
    have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
    obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
    have hklt := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
  · exact r1Ok_snoc_nonSend cfg a tr e (by intro x m; simp [e]) hR1
  · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss hout hr2 ⊢
      exact hR2.1 j z n hj hss y hocc hout r2 hr2
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
      have hi1 := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
      rcases hk with hk | ⟨hph, hpo, hk⟩
      · have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], Or.inl (by rwa [getElem?_snoc_lt hklt])⟩
      · have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
          Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt hklt]⟩⟩
  · intro i ti c hct hi
    have hilt := lt_of_getElem?_snoc_ne hi (hne_to ti c hct).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)]
    rcases hTimClose i ti c hct hi with
      ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
    · have hjlt := lt_of_inResponse hir
      left
      refine ⟨j, te, y, r2, by rwa [inResponse_snoc_le tr e (by omega)],
        by rwa [getElem?_snoc_lt (by omega)], ?_⟩
      rw [take_snoc_le tr e (by omega)]
      exact ⟨hpa, heo, hr2, hreach, hsyn⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hKeepAlive pe h; trivial
  · refine ⟨fun pe hpe => by
      rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hCongRec.1 pe h; trivial,
      fun i ti hi hest hcs heo hprobe j x m hij hj hss hdata => ?_,
      fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
      fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hest hcs heo hprobe
      rw [take_snoc_le tr e (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
        hCongRec.2.1 i ti hi hest hcs heo hprobe j x m hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hcwnd,
        fun hnr0 => by rw [take_snoc_le tr e (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hacks hrec hlep hpc
      rw [take_snoc_le tr e (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
        hCongRec.2.2.1 i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hle⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hpc hss
      rw [take_snoc_le tr e (by omega : i + 1 ≤ tr.length)] at hcap
      obtain ⟨k, tk, cv, hik, hkj, hk⟩ :=
        hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
  · intro i j s n x m hij hi hj hss hout
    have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
    rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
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
    rw [List.range_succ, List.filter_append]
    have hfl : (decide (i < tr.length ∧ tr.length ≤ reactionEnd tr j - 1)) = false := by simp; omega
    simp only [hfl, List.filter_cons_of_neg, List.filter_nil, List.append_nil, Bool.false_eq_true, not_false_eq_true]
    refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x m hij hi hj hss hout)
    apply List.map_congr_left
    intro k hk
    have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
    rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hCwndBnd pe h; trivial
  · refine ⟨fun i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
      fun i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hmay hred hcv
      rw [take_snoc_le tr e (by omega)] at hnew
      obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
        hEceTim.1 i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [rtoAtReaction_snoc_nonReaction cfg.rto a tr e hnr hilt]⟩
    · have hklt := ecnHoldExpiry_snoc_lt hk (by simp [e, Entry.ecnHoldExpiry?])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
      rw [take_snoc_le tr e (by omega)] at hmay hred hcv
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (e'.ecnHoldExpiry? = none) :=
        fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
      rw [rtoAtReaction_snoc_nonReaction cfg.rto a tr e hnr hilt]
      exact hEceTim.2 i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
  · intro i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
    have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
    rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hest hmay hcv hred
    rw [take_snoc_le tr e (by omega)] at hss
    obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
      hEcnResp i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
    exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
      by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
  · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
      fun i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp => ?_,
      fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
      fun i ti hi => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hcv hrec hect
      rw [take_snoc_le tr e (by omega)] at hnd hnp
      obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hest hect hflight hprobe
      rw [take_snoc_le tr e (by omega)] at hnd hnp
      obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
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
  -- CloseReportOk: notice `i + 1 < tr.length + 1` means `i < tr.length`!
  · intro i hi_lt
    have hilt : i < tr.length := by simp [tr'] at hi_lt; omega
    refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
    · rw [getElem?_snoc_lt hilt] at hi
      have hi1 := hNoReset i x m hi hact
      obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x m hi hact
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]; exact hk⟩
    · rw [getElem?_snoc_lt hilt] at hi
      have hi1 := hNoClosed i ti cl hi hfin
      obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
  · intro i x m hi _ hact; dsimp only; intro hest hfin uOff huo hcu hup
    have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
    obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
    have hklt := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
      by rwa [getElem?_snoc_lt hklt], hn⟩
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hSendUrg pe h; trivial
  · intro i x m hi; dsimp only; intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
    have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt (by omega)] at hj
    rw [take_snoc_le tr e (by omega)] at hba hwu hall ⊢
    rw [take_snoc_le tr e (by omega)]
    have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
      fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt (by omega)])
    exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hUserState pe h; trivial
  · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
      refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn hmid => ?_), h3⟩
      · obtain ⟨hla, hs, hr⟩ := h1 l hl
        refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with h | h; exact hs x m h; simp [e] at h
        · rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with h | h; exact hr x m h; simp [e] at h
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        rw [getElem?_snoc_lt hjlt] at hj
        have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
            y.seg.header.flags.syn = false :=
          fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt (by omega)])
        obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn hmid'
        exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
          fun n hjn => haddr n (by rwa [getElem?_snoc_lt hjlt] at hjn)⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
      exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
  · intro hnf pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hPush hnf pe h; trivial
  · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩, ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; exact hIcmp.1 i ti ci hi
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
      · rw [take_snoc_le tr e (by omega)] at hinf hron
        have hi1 := hNoIcmp i ti ie hi hsoft hinf hron
        obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
        exact ⟨t', by rwa [getElem?_snoc_lt hi1]⟩
      · refine ⟨fun x m hk hrst => ?_, fun tk hk => ?_⟩
        · have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
          rw [getElem?_snoc_lt hklt] at hk; rw [take_snoc_le tr e (by omega)]
          have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := fun j hij hjk => by
            obtain ⟨t', r, hj⟩ := hrep j hij hjk; exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
          exact ((hIcmp.2 i ti ie hi (by omega)).2 hsoft k hik hrep').1 x m hk hrst
        · have hklt := lt_of_getElem?_snoc_ne hk (hne_abort tk).symm
          rw [getElem?_snoc_lt hklt] at hk
          have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := fun j hij hjk => by
            obtain ⟨t', r, hj⟩ := hrep j hij hjk; exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
          exact ((hIcmp.2 i ti ie hi (by omega)).2 hsoft k hik hrep').2 tk hk
    · exact hIcmpPmtu.append_neutral [e]
        (fun idx ti ie => by cases idx <;> simp [e])
        (fun idx ti lim => by cases idx <;> simp [e])
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hIpFields pe h; trivial
  · refine ⟨fun i ti y hi _ hep => ?_, ?_,
      fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
      fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
      fun i ti y hi _ => ?_,
      fun i s n ep r hi hss hep hmin => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · exact recoveryRoundOk_snoc_nonSend hLossRec.2.1 (fun _ _ h => by simp [e] at h)
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
      rw [take_snoc_le tr e (by omega)] at hrep; rw [take_snoc_le tr e (by omega)] at hcub hpc
      rw [reactionEnd_snoc_nonReaction tr e hnr hilt] at hrek
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ j →
               ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro j hij hjk e' hj
        have hm := hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
        cases e' with
        | congestion t' c' =>
          intro hre pc' hpc'
          exact hm (by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt]) pc'
            (by rwa [take_snoc_le tr e (by omega)])
        | _ => exact hm
      exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt (by omega)] at hi'; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hrep; rw [take_snoc_le tr e (by omega)] at hss
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hre_eq := reactionEnd_snoc_nonReaction tr e hnr hjlt
      have hre_le := reactionEnd_le_length tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      rw [hre_eq] at hmid ⊢
      rw [maxSmssInRange_snoc_lt tr e hhi_lt]
      simp only [tr', List.length_append, List.length_singleton]
      rw [List.range_succ, List.filter_append]
      have hfl : (decide (i' < tr.length ∧ tr.length ≤ reactionEnd tr j - 1)) = false := by simp; omega
      simp only [List.filter_cons, List.filter_nil, hfl, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ k →
               ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro k hik hkh e' hk
        have hm := hmid k hik hkh e' (by rwa [getElem?_snoc_lt (by omega)])
        cases e' with
        | congestion t' c' =>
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
    · dsimp only; intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hss hep hmin
      simp only [tr', List.length_append, List.length_singleton]
      rw [List.range_succ, List.filter_append]
      simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, e, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
      refine le_trans (le_of_eq (congrArg List.length ?_))
        (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin)
      apply List.filter_congr
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp hk
      rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
  · intro i j x m hij hj
    have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
    rw [getElem?_snoc_lt hjlt] at hj
    obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
    exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt (by omega)] at hi),
      fun y n hi => h2 y n (by rwa [getElem?_snoc_lt (by omega)] at hi)⟩
  · intro x m hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | h; exact hRetRoute x m h; simp [e] at h
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hSendData pe h; trivial
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hSendAfter pe h; trivial
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hFinAfter pe h; trivial
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hAbortCall pe h; intro hab; rw [hno_abort] at hab; cases hab
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hRecvData pe h; trivial
  · intro i ti hi
    have hilt := lt_of_getElem?_snoc_ne hi (hne_abort ti).symm
    rw [getElem?_snoc_lt hilt] at hi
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
        by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)]⟩))))
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hRefused pe h; trivial
  · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_uc ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
      exact ⟨j, tj, hij, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
      obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
      refine ⟨fun _ => ?_, fun hq _ => ?_⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hLossDet pe h; trivial
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hSynReq pe h; trivial
  · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hexp
      have hi2 := hNoUtExp i ti hi hexp
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt],
          fun j hij hjk x m => by rw [getElem?_snoc_lt (by omega)]; exact hns j hij hjk x m⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_to ti .timeout (Or.inl rfl)).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩
  · intro i ti r hi
    have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
    rw [getElem?_snoc_lt hilt] at hi
    have hrs := hRepSound i ti r hi
    cases r with
    | closedNormally =>
      obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
      have hji := lt_of_inResponse hir
      exact ⟨j, tc, cl, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)], hfin⟩
    | aborted =>
      rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
        ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
      · have hji := lt_of_inResponse hir
        exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)], hact⟩
      · have hji := lt_of_inResponse hir
        exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)
      · have hji := lt_of_inResponse hir
        exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩))
      · have hji := lt_of_inResponse hir
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)))
      · have hji := lt_of_inResponse hir
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)))
    | refused =>
      obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
      have hji := lt_of_inResponse hir
      exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
        by rwa [getElem?_snoc_lt (by omega)], hact,
        by rwa [take_snoc_le tr e (by omega)]⟩
    | closing =>
      obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
      have hji := lt_of_inResponse hir
      exact ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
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
      exact ⟨j, t0, ie, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
        h1, h2, h3, h4, by rwa [take_snoc_le tr e (by omega)]⟩
    | excessiveRetransmission => rw [take_snoc_le tr e (by omega)]; exact hrs
    | userTimeout =>
      rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
      · have hji := lt_of_inResponse hir
        exact Or.inl ⟨j, te, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
      · have hji := lt_of_inResponse hir
        exact Or.inr ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
    | abandoned n =>
      obtain ⟨j, x, m, hir, hj, hact, hrstq, hposq, hleq⟩ := hrs
      have hji := lt_of_inResponse hir
      exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
        by rwa [getElem?_snoc_lt (by omega)], hact, hrstq,
        by rwa [take_snoc_le tr e (by omega)],
        by rwa [take_snoc_le tr e (by omega)]⟩
  · exact timestampOfferOk_snoc (fun _ _ h => by cases h) (fun _ _ h => by cases h) hTsOffer
  · exact hChallenge.snoc_nonReceive (fun _ _ h => by simp [e] at h)
  · exact hIsn.snoc_nonSend (fun _ _ h => by simp [e] at h)

private theorem endpointTraceUntimed_and_noPending_snoc_report_after_close
    (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (t : Nat) (cause : CloseCause) (rep : Report) (hc : cause ≠ .timeout)
    (normal : cause = .finished ∨ cause = .timeWaitDone → rep = .closedNormally)
    (noQuench : ∀ code, rep ≠ .icmp false 4 code)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t cause)]) reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (sound : ∀ i u r, i = tr.length + 1 →
      let grown := tr ++ [.wire (.closed t cause)] ++ [.report t rep]
      grown[i]? = some (.report u r) →
      match r with
      | .closedNormally =>
        ∃ j tc c, inResponse grown j i = true ∧ grown[j]? = some (.wire (.closed tc c)) ∧
          (c = .finished ∨ c = .timeWaitDone)
      | .icmp ipv6 typ code =>
        ∃ j ti e, inResponse grown j i = true ∧ grown[j]? = some (.icmp ti e) ∧
          e.ipv6 = ipv6 ∧ e.type = typ ∧ e.code = code ∧
          e.sourceQuench = false ∧ e.seqInFlight a (proj (grown.take j)) = true
      | _ => False)
    (kind : rep = .closedNormally ∨ ∃ v6 typ code, rep = .icmp v6 typ code) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.wire (.closed t cause)] ++ [.report t rep]) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.wire (.closed t cause)] ++ [.report t rep]) reopened := by
  set tr1 := tr ++ [.wire (.closed t cause)] with htr1_def
  let rpt : Entry Message := .report t rep
  let tr2 := tr1 ++ [rpt]
  have htr1_len : tr1.length = tr.length + 1 := by simp [htr1_def]
  have hproj : proj tr2 = proj tr1 := by
    simp [tr2, rpt, proj, List.filterMap_append, Entry.event?]
  -- Key firewall: `.wire (.closed t cause)` at `tr.length` has `isReaction = false`,
  -- so for EVERY `j < tr.length`, `reactionEnd tr2 j = reactionEnd tr1 j`!
  have hre_eq : ∀ j, j < tr.length → reactionEnd tr2 j = reactionEnd tr1 j := by
    intro j hj
    unfold reactionEnd
    dsimp only
    have hdrop : tr2.drop (j + 1) = (tr.drop (j + 1) ++ [.wire (.closed t cause)]) ++ [rpt] := by
      simp [tr2, htr1_def, List.drop_append_of_le_length (show j + 1 ≤ tr.length by omega)]
    have hdrop1 : tr1.drop (j + 1) = tr.drop (j + 1) ++ [.wire (.closed t cause)] := by
      simp [htr1_def, List.drop_append_of_le_length (show j + 1 ≤ tr.length by omega)]
    rw [hdrop, hdrop1]
    have htw : ∀ (xs : List (Entry Message)),
        ((xs ++ [Entry.wire (.closed t cause)]) ++ [rpt]).takeWhile Entry.isReaction =
          (xs ++ [Entry.wire (.closed t cause)]).takeWhile Entry.isReaction := by
      intro xs
      induction xs with
      | nil => rfl
      | cons u v ihv =>
        simp only [List.cons_append, List.takeWhile_cons]
        cases Entry.isReaction u with
        | true => simp [List.append_assoc] at ihv ⊢; exact ihv
        | false => rfl
    rw [htw]
  have hre_le : ∀ j, j < tr.length → reactionEnd tr1 j ≤ tr.length := by
    intro j hj
    rw [htr1_def]
    have h1 := reactionEnd_snoc_nonReaction tr (.wire (.closed t cause)) rfl hj
    have h2 := reactionEnd_le_length tr hj
    rw [h1]; exact h2
  have hget1 : ∀ k < tr.length, tr1[k]? = tr[k]? := fun k hk => by rw [htr1_def, getElem?_snoc_lt hk]
  have htake1 : ∀ k ≤ tr.length, tr1.take k = tr.take k := fun k hk => by rw [htr1_def, take_snoc_le tr _ hk]
  have hre1_tr : ∀ j < tr.length, reactionEnd tr1 j = reactionEnd tr j := fun j hj => by
    rw [htr1_def, reactionEnd_snoc_nonReaction tr _ rfl hj]
  have hinr1 : ∀ a b, b ≤ tr.length → inResponse tr1 a b = inResponse tr a b := fun a b hb => by
    rw [htr1_def, inResponse_snoc_le tr _ hb]
  have hne_last : ∀ (x : Entry Message), x ≠ .wire (.closed t cause) → ∀ i, tr1[i]? = some x → i < tr.length := by
    intro x hne i hi
    rw [htr1_def] at hi
    exact lt_of_getElem?_snoc_ne hi hne
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, hVal,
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
  have hne_abort : ∀ t0, rpt ≠ .wire (.closed t0 .abort) := fun _ h => by simp [rpt] at h
  have hne_to : ∀ t0 c, (c = .timeout ∨ c = .toListenTimeout) → rpt ≠ .wire (.closed t0 c) :=
    fun _ _ _ h => by simp [rpt] at h
  have hne_cl : ∀ t0 c, rpt ≠ .wire (.closed t0 c) := fun _ _ h => by simp [rpt] at h
  have hne_recv : ∀ x m, rpt ≠ .received x m := fun _ _ h => by simp [rpt] at h
  have hne_sent : ∀ x m, rpt ≠ .sent x m := fun _ _ h => by simp [rpt] at h
  have hne_icmp : ∀ t0 ie, rpt ≠ .icmp t0 ie := fun _ _ h => by simp [rpt] at h
  have hne_tim : ∀ t0, rpt ≠ .timerExpired t0 := fun _ h => by simp [rpt] at h
  have hne_loss : ∀ t0 y, rpt ≠ .lossDetected t0 y := fun _ _ h => by simp [rpt] at h
  have hne_user : ∀ t0 c, rpt ≠ .user t0 c := fun _ _ h => by simp [rpt] at h
  have hne_ref : ∀ t0 c er, rpt ≠ .refused t0 c er := fun _ _ _ h => by simp [rpt] at h
  have hne_rtt : ∀ t0 r, rpt ≠ .rtt t0 r := fun _ _ h => by simp [rpt] at h
  have hne_cong : ∀ t0 c, rpt ≠ .congestion t0 c := fun _ _ h => by simp [rpt] at h
  have hne_cwnd : ∀ t0, rpt ≠ .wire (.cwndReduced t0) := fun _ h => by simp [rpt] at h
  have ht1 : ∀ x ∈ tr1, x.time ≤ t := by
    intro x hx
    rw [htr1_def, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl; exact ht x h; exact Nat.le_refl _
  constructor
  · refine ⟨?_, ?_, hCfgV, hTsEq, by rw [hproj]; exact hVal,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl; exact hShape x h; trivial
    · intro i j hij x y hx hy
      have hjlt : j < tr1.length + 1 := by
        have hlen := (List.getElem?_eq_some_iff.mp hy).1
        simp only [tr2, List.length_append, List.length_singleton] at hlen
        exact hlen
      by_cases hjeq : j = tr1.length
      · subst hjeq
        have hy' : y = rpt := by
          rw [List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero] at hy
          exact (Option.some.inj hy).symm
        subst hy'
        rw [getElem?_snoc_lt (by omega)] at hx
        exact ht1 x (List.mem_of_getElem? hx)
      · rw [getElem?_snoc_lt (by omega)] at hx; rw [getElem?_snoc_lt (by omega)] at hy
        exact hTimes i j hij x y hx hy
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hRttClear pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hRetxTim pe h; trivial
    · intro i j t0 hij hi hne; dsimp only; intro x m hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr1 rpt (by omega)] at hne hsack
      rw [take_snoc_le tr1 rpt (by omega), take_snoc_le tr1 rpt (by omega)] at hlt
      rw [take_snoc_le tr1 rpt (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr1[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_snoc_lt (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne x m hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr1 rpt (by omega)], hocc⟩
    · intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne hk (hne_rtt tk r).symm
      rw [getElem?_snoc_lt hklt] at hk
      obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, x, m, hjk, by rwa [take_snoc_le tr1 rpt (by omega)],
        by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
      · exact Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)], hr,
          by rwa [take_snoc_le tr1 rpt (by omega)]⟩
      · exact Or.inr ⟨by rwa [take_snoc_le tr1 rpt (by omega)], hticks⟩
    · intro i j s n x m hij _ hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      have hjlt0 := hne_last (.received x m) (by simp) j hj
      rw [hget1 i (by omega)] at hi; rw [hget1 j hjlt0] at hj
      rw [take_snoc_le tr1 rpt (by omega)] at hss honce
      rw [take_snoc_le tr1 rpt (by omega), take_snoc_le tr1 rpt (by omega)] at hout
      rw [htake1 i (by omega)] at hss
      rw [htake1 j (by omega)] at honce
      rw [htake1 j (by omega), htake1 (j + 1) (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [.wire (.closed t cause)] i j hjlt0).mp
        (by simpa only [htr1_def] using
          (rttSamplingPossible_append a tr1 [rpt] i j hjlt).mp hsampling)
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hre_eq j hjlt0, hre1_tr j hjlt0]
      exact ⟨k, hik, hkre, tk, r, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk⟩
    · exact r1Ok_snoc_nonSend cfg a tr1 rpt hne_sent hR1
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent z n).symm
        rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr1 rpt (by omega)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.timerExpired ti) (by simp) i hi
        rw [take_snoc_le tr1 rpt (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr1.length := by simp [htr1_def]; omega
        obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hpo, hk⟩
        · have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)], Or.inl (by rwa [getElem?_snoc_lt hklt])⟩
        · have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)],
            Or.inr ⟨by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)],
              by rwa [getElem?_snoc_lt hklt]⟩⟩
    · intro i ti c hct hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_to ti c hct).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr1 rpt (by omega)]
      rcases hTimClose i ti c hct hi with
        ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
      · have hjlt := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_snoc_le tr1 rpt (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], ?_⟩
        rw [take_snoc_le tr1 rpt (by omega)]
        exact ⟨hpa, heo, hr2, hreach, hsyn⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hKeepAlive pe h; trivial
    · refine ⟨fun pe hpe => by
        rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
        rcases hpe with h | rfl; exact hCongRec.1 pe h; trivial,
        fun i ti hi hest hcs heo hprobe j x m hij hj hss hdata => ?_,
        fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
        fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr1 rpt (by omega)] at hest hcs heo hprobe; rw [take_snoc_le tr1 rpt (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
          hCongRec.2.1 i ti hi hest hcs heo hprobe j x m hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hcwnd,
          fun hnr0 => by rw [take_snoc_le tr1 rpt (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr1 rpt (by omega)] at hacks hrec hlep hpc; rw [take_snoc_le tr1 rpt (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
          hCongRec.2.2.1 i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hle⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [rpt])
        rw [getElem?_snoc_lt (by omega)] at hi
        rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr1 rpt (by omega)] at hpc hss
        rw [take_snoc_le tr1 rpt (by omega : i + 1 ≤ tr1.length)] at hcap
        obtain ⟨k, tk, cv, hik, hkj, hk⟩ :=
          hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · intro i j s n x m hij hi hj hss hout
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      have hjlt0 := hne_last (.received x m) (by simp) j hj
      rw [take_snoc_le tr1 rpt (by omega)] at hss
      rw [take_snoc_le tr1 rpt (by omega), take_snoc_le tr1 rpt (by omega)] at hout
      have hre1 := hre_eq j hjlt0
      have hle1 := hre_le j hjlt0
      have hhi_lt : reactionEnd tr1 j - 1 < tr1.length := by omega
      dsimp only
      rw [hre1, maxSmssInRange_snoc_lt tr1 rpt hhi_lt]
      simp only [tr2, List.length_append, List.length_singleton]
      rw [List.range_succ, List.filter_append]
      have hfl : (decide (i < tr1.length ∧ tr1.length ≤ reactionEnd tr1 j - 1)) = false := by simp; omega
      simp only [List.filter_cons, List.filter_nil, hfl, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x m hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr1.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt hklt, take_snoc_le tr1 rpt (by omega)]
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hCwndBnd pe h; trivial
    · refine ⟨fun i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        have hilt0 := hne_last (.received x m) (by simp) i hi
        rw [take_snoc_le tr1 rpt (by omega)] at hmay hred hcv; rw [take_snoc_le tr1 rpt (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        have hrt : rtoAtReaction cfg.rto a tr2 i = rtoAtReaction cfg.rto a tr1 i := by
          unfold rtoAtReaction
          rw [hre_eq i hilt0, take_snoc_le tr1 rpt (by have := hre_le i hilt0; omega)]
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], by rwa [hrt]⟩
      · have hklt := ecnHoldExpiry_snoc_lt hk rfl
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hklt] at hk
        have hilt0 := hne_last (.received x m) (by simp) i hi
        rw [take_snoc_le tr1 rpt (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr1[j]? = some e' →
            (e'.ecnHoldExpiry? = none) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
        have hrt : rtoAtReaction cfg.rto a tr2 i = rtoAtReaction cfg.rto a tr1 i := by
          unfold rtoAtReaction
          rw [hre_eq i hilt0, take_snoc_le tr1 rpt (by have := hre_le i hilt0; omega)]
        rw [hrt]
        exact hEceTim.2 i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    · intro i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr1 rpt (by omega)] at hest hmay hcv hred; rw [take_snoc_le tr1 rpt (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)]⟩
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp => ?_,
        fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr1 rpt (by omega)] at hcv hrec hect; rw [take_snoc_le tr1 rpt (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr1 rpt (by omega)] at hest hect hflight hprobe; rw [take_snoc_le tr1 rpt (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr1 rpt (by omega)] at hest hmay hect hcv hred; rw [take_snoc_le tr1 rpt (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cwnd ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr1 rpt (by omega)], hlt, by rwa [take_snoc_le tr1 rpt (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rwa [getElem?_snoc_lt (by omega)], h1, h2,
            by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)]⟩))
    -- CloseReportOk: handle `i = tr.length` via `inResponse_next` and `i < tr.length` via `hCloseRep`!
    · intro i _
      refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.received x m) (by simp) i hi
        have hi1 : i + 1 < tr1.length := by simp [htr1_def]; omega
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rw [getElem?_snoc_lt hklt, take_snoc_le tr1 rpt (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl).symm
        rw [getElem?_snoc_lt hilt] at hi
        by_cases hieq : i = tr.length
        · subst hieq
          have closeEq : some (Entry.wire (.closed t cause) : Entry Message) =
              some (.wire (.closed ti cl)) := by
            simpa [tr1] using hi
          cases closeEq
          exact ⟨tr.length + 1, t, inResponse_next tr2 tr.length, by
            simp [tr2, tr1, rpt, normal hfin]⟩
        · have hilt0 : i < tr.length := by simp [htr1_def] at hilt; omega
          have hi1 : i + 1 < tr1.length := by simp [htr1_def]; omega
          obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    · intro i x m hi _ hact; dsimp only; intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.received x m) (by simp) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hre_eq i hilt0, hre1_tr i hilt0]
      exact ⟨k, tk, n, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk, hn⟩
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hSendUrg pe h; trivial
    · intro i x m hi; dsimp only; intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_snoc_ne hi (hne_sent x m).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt (by omega)] at hj
      rw [take_snoc_le tr1 rpt (by omega)] at hba hwu hall ⊢; rw [take_snoc_le tr1 rpt (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr1[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt (by omega)])
      exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hUserState pe h; trivial
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti ci).symm
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h; exact hs x m h; simp [rpt] at h
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h; exact hr x m h; simp [rpt] at h
        · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
          rw [getElem?_snoc_lt hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr1[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_snoc_lt hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · intro hnf pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hPush hnf pe h; trivial
    · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩, ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by
          intro same
          exact noQuench ci (Entry.report.inj same.symm).2)
        rw [getElem?_snoc_lt hilt] at hi; exact hIcmp.1 i ti ci hi
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.icmp ti ie) (by simp) i hi
        have hi1 : i + 1 < tr1.length := by simp [htr1_def]; omega
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [take_snoc_le tr1 rpt (by omega)] at hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [getElem?_snoc_lt hi1]⟩
        · refine ⟨fun x m hk hrst => ?_, fun tk hk => ?_⟩
          · have hklt := lt_of_getElem?_snoc_ne hk (hne_sent x m).symm
            rw [getElem?_snoc_lt hklt] at hk; rw [take_snoc_le tr1 rpt (by omega)]
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr1[j]? = some (.report t' r) := fun j hij hjk => by
              obtain ⟨t', r, hj⟩ := hrep j hij hjk; exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 x m hk hrst
          · have hklt := lt_of_getElem?_snoc_ne hk (hne_abort tk).symm
            rw [getElem?_snoc_lt hklt] at hk
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr1[j]? = some (.report t' r) := fun j hij hjk => by
              obtain ⟨t', r, hj⟩ := hrep j hij hjk; exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
      · exact hIcmpPmtu.append_neutral [rpt]
          (fun idx ti ie => by cases idx <;> simp [rpt])
          (fun idx ti lim => by cases idx <;> simp [rpt])
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hIpFields pe h; trivial
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_,
        fun i s n ep r hi hss hep hmin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.lossDetected ti y) (by simp) i hi
        rw [hget1 _ hilt0] at hi
        rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        rw [hre_eq i hilt0, hre1_tr i hilt0]
        exact ⟨k, tk, cv, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk, hle⟩
      · exact recoveryRoundOk_snoc_nonSend hLossRec.2.1 (fun _ _ h => by simp [rpt] at h)
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.received x m) (by simp) i hi
        rw [hget1 _ hilt0] at hi
        rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        rw [hre_eq i hilt0, hre1_tr i hilt0]
        exact ⟨k, tk, cv, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk, hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        have hklt := lt_of_getElem?_snoc_ne hk (hne_cong tk cv).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
        have hilt0 := hne_last (.received x m) (by simp) i hi
        rw [take_snoc_le tr1 rpt (by omega)] at hrep; rw [take_snoc_le tr1 rpt (by omega)] at hcub hpc
        rw [hre_eq i hilt0] at hrek
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr1[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr1 i ≤ j →
                 ∀ pc', congestionNow (tr1.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hjk e' hj
          have hm := hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion t' c' =>
            intro hre pc' hpc'
            exact hm (by rwa [hre_eq i hilt0]) pc' (by rwa [take_snoc_le tr1 rpt (by omega)])
          | _ => exact hm
        exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x' m').symm
        have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt (by omega)] at hi'; rw [getElem?_snoc_lt hjlt] at hj
        have hilt0 := hne_last (.received x m) (by simp) i hi
        have hjlt0 := hne_last (.received x' m') (by simp) j hj
        rw [take_snoc_le tr1 rpt (by omega)] at hrep; rw [take_snoc_le tr1 rpt (by omega)] at hss
        rw [take_snoc_le tr1 rpt (by omega), take_snoc_le tr1 rpt (by omega)] at hout
        have hre1 := hre_eq j hjlt0
        have hle1 := hre_le j hjlt0
        have hhi_lt : reactionEnd tr1 j - 1 < tr1.length := by omega
        rw [hre1] at hmid ⊢
        rw [maxSmssInRange_snoc_lt tr1 rpt hhi_lt]
        simp only [tr2, List.length_append, List.length_singleton]
        rw [List.range_succ, List.filter_append]
        have hfl : (decide (i' < tr1.length ∧ tr1.length ≤ reactionEnd tr1 j - 1)) = false := by simp; omega
        simp only [List.filter_cons, List.filter_nil, hfl, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr1 j - 1 → ∀ e', tr1[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr1 i ≤ k →
                 ∀ pc', congestionNow (tr1.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have hm := hmid k hik hkh e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion t' c' =>
            intro hre pc' hpc'
            exact hm (by rwa [hre_eq i hilt0]) pc' (by rwa [take_snoc_le tr1 rpt (by omega)])
          | _ => exact hm
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr1.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_snoc_lt hklt, take_snoc_le tr1 rpt (by omega)]
      · dsimp only; intro hdisj
        have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.lossDetected ti y) (by simp) i hi
        rw [hget1 _ hilt0] at hi
        rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        rw [hre_eq i hilt0, hre1_tr i hilt0]
        exact ⟨k, tk, cv, pc, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk,
          hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_sent s n).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr1 rpt (by omega)] at hss hep hmin
        simp only [tr2, List.length_append, List.length_singleton]
        rw [List.range_succ, List.filter_append]
        simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, rpt, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          List.append_nil]
        refine le_trans (le_of_eq (congrArg List.length ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin)
        apply List.filter_congr
        intro k hk
        have hklt : k < tr1.length := List.mem_range.mp hk
        rw [getElem?_snoc_lt hklt, take_snoc_le tr1 rpt (by omega)]
    · intro i j x m hij hj
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
      rw [getElem?_snoc_lt hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt (by omega)] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_snoc_lt (by omega)] at hi)⟩
    · intro x m hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | h; exact hRetRoute x m h; simp [rpt] at h
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hSendData pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hSendAfter pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hFinAfter pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hAbortCall pe h; intro _; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hRecvData pe h; trivial
    · intro i ti hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_abort ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rcases hAbortClose i ti hi with
        ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1', hr1'⟩ |
        ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
      · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [getElem?_snoc_lt (by omega)], hrec,
          by rw [hproj]; exact ht1', by rw [hproj]; exact hr1'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [getElem?_snoc_lt (by omega)], hhard,
          by rwa [take_snoc_le tr1 rpt (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr1 rpt (by omega), take_snoc_le tr1 rpt (by omega)]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩))))
      · have hjl := TcpProtoSpec.lt_of_inResponse hji
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
          by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr1 rpt (by omega)]⟩))))
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hRefused pe h; trivial
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [rpt])
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.user ti .close) (by simp) i hi
        rw [take_snoc_le tr1 rpt (by omega)] at hlv hph ⊢
        have hi1 : i + 1 < tr1.length := by simp [htr1_def]; omega
        have hi2 : i + 2 < tr1.length := by
          rw [htake1 _ (by omega)] at hlv hph
          rw [hget1 _ hilt0] at hi
          have := (hNoClose i ti hi hlv hph).1
          simp [htr1_def]; omega
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
        · have hi2' : i + 2 < tr1.length := by
            rw [htake1 _ (by omega)] at hlv hph hq
            have hi' : tr[i]? = some (.user ti .close) := by rwa [hget1 _ hilt0] at hi
            have := (hNoClose i ti hi' hlv hph).2 hq
            simp [htr1_def]; omega
          obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq hi2'
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hLossDet pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hSynReq pe h; trivial
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.timerExpired ti) (by simp) i hi
        rw [take_snoc_le tr1 rpt (by omega)] at hexp
        have hi2 : i + 2 < tr1.length := by
          have hi' : tr[i]? = some (.timerExpired ti) := by rwa [hget1 _ hilt0] at hi
          have hexp' : userTimeoutExpiredAt a (tr.take i) ti = true := by rwa [htake1 _ (by omega)] at hexp
          have := hNoUtExp i ti hi' hexp'
          simp [htr1_def]; omega
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt hklt],
            fun j hij hjk x m => by rw [getElem?_snoc_lt (by omega)]; exact hns j hij hjk x m⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_to ti .timeout (Or.inl rfl)).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.wire (.closed ti .timeout)) (by intro h; cases h; exact hc rfl) i hi
        rw [hget1 _ hilt0] at hi
        rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rw [getElem?_snoc_lt (by simp [htr1_def]; omega), htr1_def, getElem?_snoc_lt hklt]; exact hk, ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rw [inResponse_snoc_le tr1 rpt (by simp [htr1_def]; omega),
            htr1_def, inResponse_snoc_le tr _ (by omega)]; exact hir)
        · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by simp [htr1_def]; omega), htr1_def, getElem?_snoc_lt (by omega)]; exact hj,
            by rw [inResponse_snoc_le tr1 rpt (by simp [htr1_def]; omega), htr1_def, inResponse_snoc_le tr _ (by omega)]; exact hir1,
            by rw [inResponse_snoc_le tr1 rpt (by simp [htr1_def]; omega), htr1_def, inResponse_snoc_le tr _ (by omega)]; exact hir2⟩
    -- ReportSoundOk: at `i = tr1.length`, witness `j = tr.length` via `inResponse_next`!
    · intro i ti r hi
      by_cases hilt : i < tr1.length
      · rw [getElem?_snoc_lt hilt] at hi
        have hrs := hRepSound i ti r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tc, cl, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)], hfin⟩
        | aborted =>
          rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
            ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)], hact⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)))
        | refused =>
          obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_snoc_le tr1 rpt (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], hact,
            by rwa [take_snoc_le tr1 rpt (by omega)]⟩
        | closing =>
          obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tu, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)]⟩
        | urgent n =>
          obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
          have hjlt0 := hne_last (.received x m) (by simp) j hj
          exact ⟨j, x, m, hji, by rwa [hre_eq j hjlt0],
            by rwa [getElem?_snoc_lt (by omega)], hact,
            by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)],
            uOff, by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)],
            by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)]⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, t0, ie, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)],
            h1, h2, h3, h4, by rwa [take_snoc_le tr1 rpt (by omega)]⟩
        | excessiveRetransmission => rw [take_snoc_le tr1 rpt (by omega)]; exact hrs
        | userTimeout =>
          rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, te, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)],
              by rwa [take_snoc_le tr1 rpt (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)],
              by rwa [take_snoc_le tr1 rpt (by omega)]⟩
        | abandoned n =>
          obtain ⟨j, x, m, hir, hj, hact, hrstq, hposq, hleq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_snoc_le tr1 rpt (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], hact, hrstq,
            by rwa [take_snoc_le tr1 rpt (by omega)],
            by rwa [take_snoc_le tr1 rpt (by omega)]⟩
      · have hieq : i = tr1.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr2] at this; omega
        subst hieq
        have reportEq : some rpt = some (Entry.report ti r) := by
          simpa only [tr2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero] using hi
        obtain ⟨rfl, rfl⟩ := Entry.report.inj (Option.some.inj reportEq)
        have witness := sound tr1.length t rep htr1_len hi
        rcases kind with rfl | ⟨_, _, _, rfl⟩ <;> exact witness
    -- ListenSynAckTsOk
    · exact timestampOfferOk_snoc (fun _ _ h => by cases h) (fun _ _ h => by cases h) hTsOffer
    · exact hChallenge.snoc_nonReceive (fun _ _ h => by simp [rpt] at h)
    · exact hIsn.snoc_nonSend (fun _ _ h => by simp [rpt] at h)
  -- NoPendingEndpointObligations on `tr2 = tr ++ [.wire (.closed t cause)] ++ [.report t .closedNormally]`!
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x m hi hact
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.received x m) (by simp) i hi
      simp [tr2, tr1]; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl).symm
      simp [tr2, tr1] at hilt ⊢; omega
    · intro i x m hi hact; dsimp only; intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.received x m) (by simp) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hre_eq i hilt0, hre1_tr i hilt0]
      exact ⟨k, tk, n, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk, hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.icmp ti ie) (by simp) i hi
      simp [tr2, tr1]; omega
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.user ti .close) (by simp) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [tr2, tr1, List.length_append, List.length_singleton]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.timerExpired ti) (by simp) i hi
      simp [tr2, tr1]; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.lossDetected ti y) (by simp) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hre_eq i hilt0, hre1_tr i hilt0]
      exact ⟨k, tk, cv, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk, hle⟩
    · intro i x m hi hrep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.received x m) (by simp) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hre_eq i hilt0, hre1_tr i hilt0]
      exact ⟨k, tk, cv, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk, hle⟩
    · intro i ti y hi; dsimp only; intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.lossDetected ti y) (by simp) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hre_eq i hilt0, hre1_tr i hilt0]
      exact ⟨k, tk, cv, pc, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk,
        hpc, h1, h2, h3, h4⟩
    · intro i j s n x m hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      have hjlt0 := hne_last (.received x m) (by simp) j hj
      rw [htr1_def, getElem?_snoc_lt (by omega)] at hi; rw [htr1_def, getElem?_snoc_lt hjlt0] at hj
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hss honce
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hout
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [.wire (.closed t cause)] i j hjlt0).mp
        (by simpa only [htr1_def] using
          (rttSamplingPossible_append a tr1 [rpt] i j hjlt).mp hsampling)
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hre_eq j hjlt0, hre1_tr j hjlt0]
      exact ⟨k, hik, hkre, tk, r, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.timerExpired ti) (by simp) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hexp
      have := hNoUtExp i ti hi hexp
      simp [tr2, tr1]; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_to ti .timeout (Or.inl rfl)).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.wire (.closed ti .timeout)) (by intro h; cases h; exact hc rfl) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rw [getElem?_snoc_lt (by simp [htr1_def]; omega), htr1_def, getElem?_snoc_lt hklt]; exact hk, ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rw [inResponse_snoc_le tr1 rpt (by simp [htr1_def]; omega),
          htr1_def, inResponse_snoc_le tr _ (by omega)]; exact hir)
      · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by simp [htr1_def]; omega), htr1_def, getElem?_snoc_lt (by omega)]; exact hj,
          by rw [inResponse_snoc_le tr1 rpt (by simp [htr1_def]; omega), htr1_def, inResponse_snoc_le tr _ (by omega)]; exact hir1,
          by rw [inResponse_snoc_le tr1 rpt (by simp [htr1_def]; omega), htr1_def, inResponse_snoc_le tr _ (by omega)]; exact hir2⟩

/-- Appending `.report t .closedNormally` right after `.wire (.closed t cause)`
(where `cause = .finished ∨ cause = .timeWaitDone`) preserves `EndpointTraceUntimed`
AND restores full `NoPendingEndpointObligations`! -/
theorem endpointTraceUntimed_and_noPending_snoc_report_closedNormally
    (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (t : Nat) (cause : CloseCause) (hc : cause = .finished ∨ cause = .timeWaitDone)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t cause)]) reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.wire (.closed t cause)] ++ [.report t .closedNormally]) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.wire (.closed t cause)] ++ [.report t .closedNormally]) reopened := by
  refine endpointTraceUntimed_and_noPending_snoc_report_after_close net a tr reopened t cause
    .closedNormally (by rcases hc with rfl | rfl <;> (intro h; cases h))
    (fun _ => rfl) (fun _ h => by cases h) htr hno ht ?_ (Or.inl rfl)
  intro i ti r index
  dsimp only
  intro reportAt
  subst i
  have same : some (Entry.report t .closedNormally : Entry Message) = some (.report ti r) := by
    rw [← reportAt]
    simp
  obtain ⟨rfl, rfl⟩ := Entry.report.inj (Option.some.inj same)
  refine ⟨tr.length, t, cause, inResponse_next _ _, by simp, hc⟩

/-- The report queued by a hard ICMP handler is in the response to the same
quoted error that closed the opening incarnation. -/
theorem endpointTraceUntimed_and_noPending_snoc_report_hardIcmp
    (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (t : Nat) (ie : IcmpError Message) (passive : Bool)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.icmp t ie] ++ [.wire (.closed t (.hardIcmp passive))]) reopened)
    (hno : NoPendingEndpointObligations cfg a (tr ++ [.icmp t ie]) reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hquench : ie.sourceQuench = false) (hflight : ie.seqInFlight a (proj tr) = true) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.icmp t ie] ++ [.wire (.closed t (.hardIcmp passive))] ++
        [.report t (.icmp ie.ipv6 ie.type ie.code)]) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.icmp t ie] ++ [.wire (.closed t (.hardIcmp passive))] ++
        [.report t (.icmp ie.ipv6 ie.type ie.code)]) reopened := by
  refine endpointTraceUntimed_and_noPending_snoc_report_after_close net a (tr ++ [.icmp t ie])
    reopened t (.hardIcmp passive) (.icmp ie.ipv6 ie.type ie.code)
    (by intro h; cases h) (by rintro (h | h) <;> cases h) ?_ htr hno ?_ ?_
    (Or.inr ⟨_, _, _, rfl⟩)
  · intro code same
    have fields := Report.icmp.inj same
    simp [IcmpError.sourceQuench, fields.1, fields.2.1] at hquench
  · intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact ht _ he
    · exact Nat.le_refl _
  · intro i ti r index
    dsimp only
    intro reportAt
    subst i
    have same : some (Entry.report t (.icmp ie.ipv6 ie.type ie.code) : Entry Message) =
        some (.report ti r) := by
      have reportIndex : (tr ++ [Entry.icmp t ie]).length + 1 =
          ((tr ++ [Entry.icmp t ie]) ++ [Entry.wire (.closed t (.hardIcmp passive))]).length := by simp
      rw [reportIndex, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at reportAt
      exact reportAt
    obtain ⟨rfl, rfl⟩ := Entry.report.inj (Option.some.inj same)
    let grown := tr ++ [.icmp t ie] ++ [.wire (.closed t (.hardIcmp passive))] ++
      [.report t (.icmp ie.ipv6 ie.type ie.code)]
    have hlen : (tr ++ [Entry.icmp t ie]).length + 1 = tr.length + 2 := by simp
    change ∃ j ti e, inResponse grown j ((tr ++ [Entry.icmp t ie]).length + 1) = true ∧
      grown[j]? = some (.icmp ti e) ∧ e.ipv6 = ie.ipv6 ∧ e.type = ie.type ∧ e.code = ie.code ∧
      e.sourceQuench = false ∧ e.seqInFlight a (proj (grown.take j)) = true
    rw [hlen]
    refine ⟨tr.length, t, ie, ?_, ?_, rfl, rfl, rfl, hquench, ?_⟩
    · unfold inResponse
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, Bool.or_eq_true]
      refine ⟨by omega, ?_⟩
      intro j hj
      by_cases hj' : j ≤ tr.length
      · exact Or.inl hj'
      · have next : j = tr.length + 1 := by omega
        subst j
        right
        simp [grown, List.append_assoc, Entry.input]
    · simp [grown, List.append_assoc]
    · have takeOld : grown.take tr.length = tr := by
        simp [grown, List.append_assoc, List.take_append_of_le_length]
      rw [takeOld]
      exact hflight

/-- Appending `.sent (abortTx net pair (sndState a (proj tr)).nxt t) (abortMore cfg tr pair)`
after `.reclaimed t` preserves `EndpointTraceUntimed` and `NoPendingEndpointObligations`! -/
theorem endpointTraceUntimed_and_noPending_snoc_abortRst
    (net : Network) (pair : Pair Address) (hnet : network pair = some net)
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) (t : Nat) (j_recl : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hrecl_lt : j_recl < tr.length)
    (hrecl_at : tr[j_recl]? = some (.reclaimed t))
    (hno_icmp_after : ∀ i t0 ie, j_recl < i → tr[i]? ≠ some (.icmp t0 ie))
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ [.sent (abortTx net pair (sndState a (proj tr)).nxt t) (abortMore cfg tr pair)])))
    (hloc : (∀ y n, Entry.sent y n ∈ tr → n.localAddress = pair.localSocket.address) ∧
      (∀ y n, Entry.received y n ∈ tr → n.localAddress = pair.localSocket.address)) :
    let tx := abortTx net pair (sndState a (proj tr)).nxt t
    let m := abortMore cfg tr pair
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.sent tx m]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [.sent tx m]) reopened := by
  let tx := abortTx net pair (sndState a (proj tr)).nxt t
  let m := abortMore cfg tr pair
  let e : Entry Message := .sent tx m
  let tr' := tr ++ [e]
  have hnr : e.isReaction = false := rfl
  have hss_false : ∀ p0, streamSend a p0 tx.seg = false := fun _ => rfl
  have hka_false : ∀ st0, keepAliveForm st0 tx.seg = false := fun _ => by
    simp [keepAliveForm, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]
  have hdata_nil : tx.seg.data = [] := rfl
  have hsyn_false : tx.seg.header.flags.syn = false := rfl
  have hfin_false : tx.seg.header.flags.fin = false := rfl
  have hrst_true : tx.seg.header.flags.rst = true := rfl
  have hba_false : ∀ p0, bareAck a p0 tx.seg = false := fun _ => rfl
  have hnd_false : ∀ p0, newData a p0 tx.seg = false := fun _ => rfl
  have hno_zero : ∀ p0, newOctets a p0 tx.seg = 0 := fun _ => rfl
  have hne_recv : ∀ x n, e ≠ .received x n := fun _ _ h => by simp [e] at h
  have hne_user : ∀ t0 c, e ≠ .user t0 c := fun _ _ h => by simp [e] at h
  have hne_ref : ∀ t0 c er, e ≠ .refused t0 c er := fun _ _ _ h => by simp [e] at h
  have hne_tim : ∀ t0, e ≠ .timerExpired t0 := fun _ h => by simp [e] at h
  have hne_rtt : ∀ t0 r, e ≠ .rtt t0 r := fun _ _ h => by simp [e] at h
  have hne_cong : ∀ t0 c, e ≠ .congestion t0 c := fun _ _ h => by simp [e] at h
  have hne_cwnd : ∀ t0, e ≠ .wire (.cwndReduced t0) := fun _ h => by simp [e] at h
  have hne_rep : ∀ t0 r, e ≠ .report t0 r := fun _ _ h => by simp [e] at h
  have hne_icmp : ∀ t0 ie, e ≠ .icmp t0 ie := fun _ _ h => by simp [e] at h
  have hne_loss : ∀ t0 y, e ≠ .lossDetected t0 y := fun _ _ h => by simp [e] at h
  have hne_cl : ∀ t0 c, e ≠ .wire (.closed t0 c) := fun _ _ h => by simp [e] at h
  have hproj' : proj tr' = proj tr ++ [.sent tx] := by
    simp [tr', e, proj, List.filterMap_append, Entry.event?]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by rw [hproj']; exact abortTx_rxs _ _ _ _ _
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
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl; exact hShape x h; trivial
    · intro i j hij x y hx hy
      have hjlt : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hy).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq
        have hy' : y = e := Option.some.inj (by simpa [tr'] using hy.symm)
        subst hy'
        rw [getElem?_snoc_lt (by omega)] at hx
        exact ht x (List.mem_of_getElem? hx)
      · rw [getElem?_snoc_lt (by omega)] at hx; rw [getElem?_snoc_lt (by omega)] at hy
        exact hTimes i j hij x y hx hy
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hRttClear pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hRetxTim pe h
      · intro _ y hret
        unfold retransmits at hret
        change (streamSend a (proj tr) tx.seg && occupies tx.seg y && outstanding (sndState a (proj tr)) y) = true at hret
        rw [hss_false] at hret; cases hret
    · intro i j t0 hij hi hne; dsimp only; intro x n hj hsack hmid hlt hdata hretx z hz
      by_cases hjlt : j < tr.length
      · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hne hsack
        rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hlt
        rw [take_snoc_le tr e (by omega)] at hretx hz
        have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
            r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
          hmid k hik hkj r m' (by rwa [getElem?_snoc_lt (by omega)])
        obtain ⟨k, y, n', hik, hkj, hk, hss, hocc⟩ :=
          hTimResend i j t0 hij hi hne x n hj hsack hmid' hlt hdata hretx z hz
        exact ⟨k, y, n', hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)], hocc⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        exact absurd hdata_nil hdata
    · intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne hk (hne_rtt tk r).symm
      rw [getElem?_snoc_lt hklt] at hk
      obtain ⟨j, x, n, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, x, n, hjk, by rwa [take_snoc_le tr e (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, n', hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
      · exact Or.inl ⟨i, s, n', hij, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], hr,
          by rwa [take_snoc_le tr e (by omega)]⟩
      · exact Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], hticks⟩
    · intro i j s n x n' hij _ hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x n').symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss honce
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x n' hij hi hj hss honce hout hsamp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
    · intro i j x n z n' y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
      by_cases hjlt : j < tr.length
      · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hss1
        rw [take_snoc_le tr e (by omega)] at hss2 hreach hpa
        have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
            streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
          fun k hik hkj w o hk hsw =>
            hmid k hik hkj w o (by rwa [getElem?_snoc_lt (by omega)])
              (by rwa [take_snoc_le tr e (by omega)])
        obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j x n z n' y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
        refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_snoc_lt (by omega)]⟩, fun hron => ?_⟩
        rw [take_snoc_le tr e (by omega)] at hron
        obtain ⟨k2, t2, h2s, h2r, hk2⟩ := hrep hron
        have hk2lt : k2 < tr.length := Nat.lt_trans (h2s.elim (·.1) (·.1)) hjlt
        exact ⟨k2, t2, sameR1Stall_of_take_eq a tr (tr ++ [e]) y k2 j
          (take_snoc_le tr e (Nat.le_of_lt hjlt)).symm h2s,
          by rwa [take_snoc_le tr e (Nat.le_of_lt hk2lt)], by rwa [getElem?_snoc_lt hk2lt]⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        rw [hss_false] at hss2; cases hss2
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hss hout hr2 ⊢
          exact hR2.1 j z n hj hss y hocc hout r2 hr2
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [hss_false] at hss; cases hss
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
        have hi1 := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hpo, hk⟩
        · have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], Or.inl (by rwa [getElem?_snoc_lt hklt])⟩
        · have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
            Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
              by rwa [getElem?_snoc_lt hklt]⟩⟩
    · intro i ti c hct hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti c).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)]
      rcases hTimClose i ti c hct hi with
        ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
      · have hjlt := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], ?_⟩
        rw [take_snoc_le tr e (by omega)]
        exact ⟨hpa, heo, hr2, hreach, hsyn⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hKeepAlive pe h
      · intro hka; rw [hka_false] at hka; cases hka
    · refine ⟨fun pe hpe => by
        rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
        rcases hpe with h | rfl; exact hCongRec.1 pe h; trivial,
        fun i ti hi hest hcs heo hprobe j x n hij hj hss hdata => ?_,
        fun i x n hi hacks hrec hlep pc hpc j s n' hij hj hss hdata => ?_,
        fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hest hcs heo hprobe; rw [take_snoc_le tr e (by omega)] at hss
          obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
            hCongRec.2.1 i ti hi hest hcs heo hprobe j x n hij hj hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hcwnd,
            fun hnr0 => by rw [take_snoc_le tr e (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; exact absurd hdata_nil hdata
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hacks hrec hlep hpc; rw [take_snoc_le tr e (by omega)] at hss
          obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
            hCongRec.2.2.1 i x n hi hacks hrec hlep pc hpc j s n' hij hj hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hle⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; exact absurd hdata_nil hdata
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt (by omega)] at hi
          rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hpc hss
          rw [take_snoc_le tr e (by omega : i + 1 ≤ tr.length)] at hcap
          obtain ⟨k, tk, cv, hik, hkj, hk⟩ :=
            hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst j
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          exact absurd hdata_nil hdata
    · intro i j s n x n' hij hi hj hss hout
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x n').symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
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
      rw [List.range_succ, List.filter_append]
      have hfl : (decide (i < tr.length ∧ tr.length ≤ reactionEnd tr j - 1)) = false := by simp; omega
      simp only [List.filter_cons, List.filter_nil, hfl, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x n' hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hCwndBnd pe h
      · intro hss; rw [hss_false] at hss; cases hss
    · refine ⟨fun i x n hi hact hece hmay hred cv hcv hcwnd j s n' hij hj hnew => ?_,
        fun i x n hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · by_cases hjlt : j < tr.length
        · have hilt : i < tr.length := by omega
          rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hmay hred hcv; rw [take_snoc_le tr e (by omega)] at hnew
          obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
            hEceTim.1 i x n hi hact hece hmay hred cv hcv hcwnd j s n' hij hj hnew
          exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [rtoAtReaction_snoc_nonReaction cfg.rto a tr e hnr hilt]⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; change 0 < newOctets a _ tx.seg at hnew; rw [hno_zero] at hnew; omega
      · have hklt := ecnHoldExpiry_snoc_lt hk rfl
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
        rw [take_snoc_le tr e (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (e'.ecnHoldExpiry? = none) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
        rw [rtoAtReaction_snoc_nonReaction cfg.rto a tr e hnr hilt]
        exact hEceTim.2 i x n hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    · intro i x n pc hi hact hece hest hmay hcv hred j s n' hij hj hss hdata
      by_cases hjlt : j < tr.length
      · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hmay hcv hred; rw [take_snoc_le tr e (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
          hEcnResp i x n pc hi hact hece hest hmay hcv hred j s n' hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj; exact absurd hdata_nil hdata
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect hflight hprobe j x n hij hj hnsyn hnd hnp => ?_,
        fun i x n pc hi hact hece hest hmay hect hcv hcwnd hred j s n' hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hcv hrec hect; rw [take_snoc_le tr e (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x n hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; change newData a _ tx.seg = true at hnd; rw [hnd_false] at hnd; cases hnd
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hest hect hflight hprobe; rw [take_snoc_le tr e (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight hprobe j x n hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; change newData a _ tx.seg = true at hnd; rw [hnd_false] at hnd; cases hnd
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hest hmay hect hcv hred; rw [take_snoc_le tr e (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hCwndRed.2.2.1 i x n pc hi hact hece hest hmay hect hcv hcwnd hred j s n' hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; change newData a _ tx.seg = true at hnd; rw [hnd_false] at hnd; cases hnd
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cwnd ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, n, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr e (by omega)], hlt, by rwa [take_snoc_le tr e (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, n, by rwa [getElem?_snoc_lt (by omega)], h1, h2,
            by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩))
    · intro i _
      refine ⟨fun x n hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hi1 := hNoReset i x n hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x n hi hact
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hi1 := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    · intro i x n hi _ hact; dsimp only; intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, nv, hik, hkre, hk, hn⟩ := hNoUrg i x n hi hact hest hfin uOff huo hcu hup
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, nv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hn⟩
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hSendUrg pe h
      · intro hrst; rw [hrst_true] at hrst; cases hrst
    · intro i x n hi; dsimp only; intro hba hwu hall j tj n' hji hj hack hnsyn hnrst hmid
      by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt (by omega)] at hj
        rw [take_snoc_le tr e (by omega)] at hba hwu hall ⊢; rw [take_snoc_le tr e (by omega)]
        have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
            !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
          fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt (by omega)])
        exact hWinUpd i x n hi hba hwu hall j tj n' hji hj hack hnsyn hnrst hmid'
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi; rw [hba_false] at hba; cases hba
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hUserState pe h; trivial
    -- OpenOk: `m.localAddress = pair.localSocket.address = net.localAddress = l`, and `syn = false`!
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x n hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti ci).symm
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x n hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun x n hx => ?_, fun x n hx => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h
            · exact hs x n h
            · simp only [e, Entry.sent.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              show pair.localSocket.address = l
              rw [← network_localAddress hnet, hla]
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h; exact hr x n h; simp [e] at h
        · by_cases hjlt : j < tr.length
          · rw [getElem?_snoc_lt hjlt] at hj
            have hmid' : ∀ k, i < k → k < j → ∀ y o, tr[k]? = some (.sent y o) →
                y.seg.header.flags.syn = false :=
              fun k hik hkj y o hk => hmid k hik hkj y o (by rwa [getElem?_snoc_lt (by omega)])
            obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x n hij hj hsyn hmid'
            exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
              fun o hjn => haddr o (by rwa [getElem?_snoc_lt hjlt] at hjn)⟩
          · have hjeq : j = tr.length := by
              have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
            subst hjeq
            simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj; rw [hsyn_false] at hsyn; cases hsyn
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
          obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x n hij hj hsyn
          exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.isInitialSyn] at hsyn
    · intro hnf pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hPush hnf pe h
      · intro hpos; rw [hno_zero] at hpos; omega
    -- IcmpOk: `j_recl` with `.reclaimed t` breaks any all-reports chain between earlier `.icmp` and `tr.length`!
    · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩, ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_rep ti _).symm
        rw [getElem?_snoc_lt hilt] at hi; exact hIcmp.1 i ti ci hi
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
        rw [getElem?_snoc_lt hilt] at hi
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [take_snoc_le tr e (by omega)] at hinf hron
          have hi1 := hNoIcmp i ti ie hi hsoft hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [getElem?_snoc_lt hi1]⟩
        · refine ⟨fun x n hk hrst => ?_, fun tk hk => ?_⟩
          · by_cases hklt : k < tr.length
            · rw [getElem?_snoc_lt hklt] at hk; rw [take_snoc_le tr e (by omega)]
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk; exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie hi (by omega)).2 hsoft k hik hrep').1 x n hk hrst
            · have hkeq : k = tr.length := by
                have := (List.getElem?_eq_some_iff.mp hk).1; simp [tr'] at this; omega
              subst hkeq
              have hi_lt_recl : i < j_recl := by
                by_contra hge
                by_cases heq : i = j_recl
                · subst heq; rw [hrecl_at] at hi; cases hi
                · exact hno_icmp_after i ti ie (by omega) hi
              obtain ⟨t', r, hrep_j⟩ := hrep j_recl hi_lt_recl hrecl_lt
              rw [getElem?_snoc_lt hrecl_lt, hrecl_at] at hrep_j; cases hrep_j
          · have hklt := lt_of_getElem?_snoc_ne hk (hne_cl tk .abort).symm
            rw [getElem?_snoc_lt hklt] at hk
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := fun j hij hjk => by
              obtain ⟨t', r, hj⟩ := hrep j hij hjk; exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi (by omega)).2 hsoft k hik hrep').2 tk hk
      · exact hIcmpPmtu.append_neutral [e]
          (fun idx ti ie => by cases idx <;> simp [e])
          (fun idx ti lim => by cases idx <;> simp [e])
    -- IpFieldsOk: `abortMore` directly matches `ttlNow`, `userRoute`, and `returnRoutes.head?`!
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hIpFields pe h
      · refine ⟨rfl, ?_⟩
        dsimp only [m, abortMore]
        cases hur : userRoute tr with
        | some r => rfl
        | none =>
          intro hop hne_rr
          simp only [hop, ↓reduceIte]
          cases hrr : returnRoutes tr with
          | nil => exact absurd hrr hne_rr
          | cons r0 rest => exact ⟨r0, List.mem_cons_self, rfl⟩
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x n hi hrep _ => ?_, fun i x n hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x n' hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_,
        fun i s n ep r hi hss hep hmin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
          by rwa [getElem?_snoc_lt hklt], hle⟩
      · exact recoveryRoundOk_snoc_noStreamSend hLossRec.2.1 (fun y n h => by
          obtain ⟨rfl, _⟩ := Entry.sent.inj h.symm
          exact hss_false _)
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x n hi hrep
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
          by rwa [getElem?_snoc_lt hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n).symm
        have hklt := lt_of_getElem?_snoc_ne hk (hne_cong tk cv).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
        rw [take_snoc_le tr e (by omega)] at hrep; rw [take_snoc_le tr e (by omega)] at hcub hpc
        rw [reactionEnd_snoc_nonReaction tr e hnr hilt] at hrek
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ j →
                 ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hjk e' hj
          have hm := hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion t' c' =>
            intro hre pc' hpc'
            exact hm (by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt]) pc'
              (by rwa [take_snoc_le tr e (by omega)])
          | _ => exact hm
        exact hLossRec.2.2.2.1 i x n hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x' m').symm
        have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n').symm
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt (by omega)] at hi'; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hrep; rw [take_snoc_le tr e (by omega)] at hss
        rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
        have hre_eq := reactionEnd_snoc_nonReaction tr e hnr hjlt
        have hre_le := reactionEnd_le_length tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre_eq] at hmid ⊢
        rw [maxSmssInRange_snoc_lt tr e hhi_lt]
        simp only [tr', List.length_append, List.length_singleton]
        rw [List.range_succ, List.filter_append]
        have hfl : (decide (i' < tr.length ∧ tr.length ≤ reactionEnd tr j - 1)) = false := by simp; omega
        simp only [List.filter_cons, List.filter_nil, hfl, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have hm := hmid k hik hkh e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion t' c' =>
            intro hre pc' hpc'
            exact hm (by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt]) pc'
              (by rwa [take_snoc_le tr e (by omega)])
          | _ => exact hm
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n x n' hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
      · dsimp only; intro hdisj
        have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
          by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
      · by_cases hilt : i < tr.length
        · rw [getElem?_snoc_lt hilt] at hi
          rw [take_snoc_le tr e (by omega)] at hss hep hmin
          simp only [tr', List.length_append, List.length_singleton]
          rw [List.range_succ, List.filter_append]
          have hfilt_last : List.filter (fun k => decide (i ≤ k) &&
              match (tr ++ [e])[k]? with
              | some (.sent z _) => decide (z.t < s.t + r) &&
                  streamSend a (proj ((tr ++ [e]).take k)) z.seg && decide (0 < z.seg.segLen) &&
                  (lossEpisode a ((tr ++ [e]).take k)).1.isSome
              | _ => false) [tr.length] = [] := by
            simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, List.take_left, e]
            rw [hss_false]
            simp
          change (List.filter (fun k => decide (i ≤ k) &&
              match (tr ++ [e])[k]? with
              | some (.sent z _) => decide (z.t < s.t + r) &&
                  streamSend a (proj ((tr ++ [e]).take k)) z.seg && decide (0 < z.seg.segLen) &&
                  (lossEpisode a ((tr ++ [e]).take k)).1.isSome
              | _ => false) (List.range tr.length) ++
            List.filter (fun k => decide (i ≤ k) &&
              match (tr ++ [e])[k]? with
              | some (.sent z _) => decide (z.t < s.t + r) &&
                  streamSend a (proj ((tr ++ [e]).take k)) z.seg && decide (0 < z.seg.segLen) &&
                  (lossEpisode a ((tr ++ [e]).take k)).1.isSome
              | _ => false) [tr.length]).length ≤ _
          rw [hfilt_last, List.append_nil]
          refine le_trans (le_of_eq (congrArg List.length ?_))
            (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin)
          apply List.filter_congr
          intro k hk
          have hklt : k < tr.length := List.mem_range.mp hk
          simp only [getElem?_snoc_lt hklt, take_snoc_le tr e (k := k) (Nat.le_of_lt hklt)]
          rfl
        · have hieq : i = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
          subst hieq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          rw [List.take_left, hss_false] at hss; cases hss
    -- LocalAddressOk: `m.localAddress = pair.localSocket.address`, matching `hloc`!
    · intro i j x n hij hj
      by_cases hjlt : j < tr.length
      · rw [getElem?_snoc_lt hjlt] at hj
        obtain ⟨h1, h2⟩ := hLocAddr i j x n hij hj
        exact ⟨fun y o hi => h1 y o (by rwa [getElem?_snoc_lt (by omega)] at hi),
          fun y o hi => h2 y o (by rwa [getElem?_snoc_lt (by omega)] at hi)⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        refine ⟨fun y o hi => ?_, fun y o hi => ?_⟩
        · rw [getElem?_snoc_lt (by omega)] at hi
          exact (hloc.1 y o (List.mem_of_getElem? hi)).symm
        · rw [getElem?_snoc_lt (by omega)] at hi
          exact (hloc.2 y o (List.mem_of_getElem? hi)).symm
    · intro x n hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | h; exact hRetRoute x n h; simp [e] at h
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hSendData pe h
      · intro hss; rw [hss_false] at hss; cases hss
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hSendAfter pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hFinAfter pe h
      · intro hfin; rw [hfin_false] at hfin; cases hfin
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hAbortCall pe h; intro _; exact hrst_true
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hRecvData pe h; trivial
    · intro i ti hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .abort).symm
      rw [getElem?_snoc_lt hilt] at hi
      rcases hAbortClose i ti hi with
        ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
        ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
      · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · -- Wait: `txs` grew by `tx`! Does `hAbortClose`'s second disjunct say `txs = []`?
        -- In that disjunct, `ended (proj tr) = true` already (because `.closed ti .abort` is at `i < tr.length`),
        -- wait: our `tr` has `ended (proj tr) = false` or `hAbortClose` is vacuous!
        -- Wait: we didn't pass `ended (proj tr) = false` to this lemma, so let's check:
        -- `ht1 : txs (proj tr) = []`, wait if `i < tr.length` has `.closed ti .abort` then `ended (proj tr) = true`!
        -- Actually `ValidTraceUntimed` on `tr ++ [.sent tx]` (`hvalid'`) ALREADY proves `ended (proj tr) = false`!
        exfalso
        have hmem_wp : (proj tr, Event.sent tx) ∈ withPrefix (proj tr') := by
          rw [hproj', TcpLayerTopHandshakeReclaim.withPrefix_snoc]; simp
        have hne_tr : ended (proj tr) = false := (hvalid'.2.2.2.2.2.2.2.2.2.2 _ hmem_wp).2.1
        have hcl_mem : Event.closed ti .abort ∈ proj tr :=
          List.mem_filterMap.mpr ⟨.wire (.closed ti .abort), List.mem_of_getElem? hi, rfl⟩
        have hend_tr : ended (proj tr) = true := by
          unfold ended
          rw [List.any_eq_true]
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hcl_mem
          exact ⟨((proj tr).take k, .closed ti .abort), Uniq.mem_withPrefix_of_getElem? _ hk, rfl⟩
        rw [hne_tr] at hend_tr; cases hend_tr
      · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [getElem?_snoc_lt (by omega)], hhard,
          by rwa [take_snoc_le tr e (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩))))
      · have hjl := TcpProtoSpec.lt_of_inResponse hji
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
          by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩))))
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hRefused pe h; trivial
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .userClose).symm
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hLossDet pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hSynReq pe h
      · change tx.seg.isInitialSyn = true → openedActively tr = true
        simp [Segment.isInitialSyn, hsyn_false]
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hexp
        have hi2 := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt],
            fun j hij hjk x n => by rw [getElem?_snoc_lt (by omega)]; exact hns j hij hjk x n⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .timeout).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
        · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩
    · intro i ti r hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_rep ti r).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hrs := hRepSound i ti r hi
      cases r with
      | closedNormally =>
        obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tc, cl, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)], hfin⟩
      | aborted =>
        rcases hrs with ⟨j, x, n, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
          ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, x, n, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)], hact⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)))
      | refused =>
        obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | closing =>
        obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      | urgent n =>
        obtain ⟨j, x, n', hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
        exact ⟨j, x, n', hji, by rwa [reactionEnd_snoc_nonReaction tr e hnr (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          uOff, by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      | icmp ipv6 typ code =>
        obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, t0, ie, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
          h1, h2, h3, h4, by rwa [take_snoc_le tr e (by omega)]⟩
      | excessiveRetransmission => rw [take_snoc_le tr e (by omega)]; exact hrs
      | userTimeout =>
        rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, te, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr e (by omega)]⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr e (by omega)]⟩
      | abandoned n =>
        obtain ⟨j, x, m, hir, hj, hact, hrstq, hposq, hleq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact, hrstq,
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
    · refine timestampOfferOk_snoc (fun _ _ h => ?_) (fun _ _ h => by cases h) hTsOffer
      cases h
      show tx.seg.isSynAck = false
      simp only [Segment.isSynAck, hsyn_false, Bool.false_and]
    · exact hChallenge.snoc_nonReceive hne_recv
    · intro fresh pe hpe
      rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with old | rfl
      · exact hIsn fresh pe old
      · intro hs
        rw [hsyn_false] at hs
        cases hs
  -- NoPendingEndpointObligations preserved!
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x n hi hact
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n).symm
      rw [getElem?_snoc_lt hilt] at hi
      have := hNoReset i x n hi hact; simp [tr']; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl).symm
      rw [getElem?_snoc_lt hilt] at hi
      have := hNoClosed i ti cl hi hfin; simp [tr']; omega
    · intro i x n hi hact; dsimp only; intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, nv, hik, hkre, hk, hn⟩ := hNoUrg i x n hi hact hest hfin uOff huo hcu hup
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, nv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hinf hron
      have := hNoIcmp i ti ie hi hsoft hinf hron; simp [tr']; omega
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
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa; simp [tr']; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · intro i x n hi hrep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x n hi hrep
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · intro i ti y hi; dsimp only; intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n x n' hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x n').symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss honce
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x n' hij hi hj hss honce hout hsamp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      have := hNoUtExp i ti hi hexp; simp [tr']; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .timeout).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩

end EndpointFinish

end TcpLayerTopRecoverable
