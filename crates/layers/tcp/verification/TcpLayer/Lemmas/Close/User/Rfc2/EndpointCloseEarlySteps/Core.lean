import TcpProtoSpec.Progress
import TcpProtoSpec.WireRoundTrip
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Close.User.Rfc2.RangeFilterSnoc
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Reclaim.EndpointTraceUntimedAndNoPendingSnocReclaimOrAbort
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim TcpLayerTopCloseUserRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseUserRfc2


namespace EndpointCloseEarlyInternal

/-! ## Unified early-CLOSE snoc steps (`.user t .close`, `.wire (.closed t .userClose)`, `.report t .closing`) -/

/-- Unified `EndpointTraceUntimed` preservation for the 3 single-entry steps of
an early `CLOSE` in `LISTEN` (`Phase.start`) or `SYN-SENT` (`Phase.synSent`):
1. `e = .user t .close` on `tr` (`connectionLive = true`, no prior `closeCall`).
2. `e = .wire (.closed t .userClose)` on `tr = pre ++ [.user t .close]`.
3. `e = .report t .closing` on `tr = pre ++ [.user t .close, .wire (.closed t .userClose)]`
   when `0 < queued a pre`.
Wait: `hno_pre` is `NoPendingEndpointObligations` on the *pre-call* prefix `pre`
(so intermediate steps 1 & 2 work even while the pending early-CLOSE obligation
for `pre.length` is being discharged!). -/
abbrev NoPendingOther {M : Type} (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M))
    (cookie : Bool := false) : Prop :=
  (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .reset → i + 1 < tr.length) ∧
  (∀ i ti cl, tr[i]? = some (.wire (.closed ti cl)) → (cl = .finished ∨ cl = .timeWaitDone ∨ cl = .handOff) →
    i + 1 < tr.length) ∧
  (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
    let p := proj (tr.take i)
    phase a (p ++ [.received x]) = .synchronized → (peerFinSeq a p).isNone = true →
    let consumed := (receivedStream (tr.take i)).length
    ∀ uOff, rxUrgentOffset a p x = some uOff → consumed < uOff →
    (match rcvUpOffset a p with
     | none => true
     | some v => decide (v ≤ consumed) || decide (v < uOff)) = true →
    ∃ k tk n, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.report tk (.urgent n)) ∧
      n = uOff - consumed) ∧
  (∀ i ti ie, tr[i]? = some (.icmp ti ie) → ie.soft = true →
    ie.seqInFlight a (proj (tr.take i)) = true → reportsOn cfg (tr.take i) = true →
    i + 1 < tr.length) ∧
  (∀ i ti, tr[i]? = some (.timerExpired ti) →
    ∀ y, earliestRtoPosition a (tr.take i) = some y →
    ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 →
    r2ReachedAtTimeout a (tr.take i) y ti r2 = true →
    probesAnswered a (proj (tr.take i)) = false → i + 1 < tr.length) ∧
  (∀ i ti y, tr[i]? = some (.lossDetected ti y) →
    (lossEpisode a (tr.take i)).1 = none →
    ∃ k tk c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion tk c) ∧
      c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss) ∧
  (∀ i x m, tr[i]? = some (.received x m) →
    repairs a (tr.take i) x = true →
    ∃ k tk c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion tk c) ∧
      c.cwnd ≤ c.ssthresh) ∧
  (∀ i ti y, tr[i]? = some (.lossDetected ti y) →
    let p := proj (tr.take i)
    let ep := lossEpisode a (tr.take i)
    ((ep.1.isSome ∧ 1 < sendCount a p y) ∨
      (ep.1.isNone ∧ ∃ w, ep.2 = some w ∧ le32 w.start y = true ∧ lt32 y w.windowEnd = true)) →
    ∃ k tk c pc, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion tk c) ∧
      congestionNow (tr.take i) = some pc ∧
      (c.cwnd < pc.cwnd ∨ pc.cwnd ≤ c.smss) ∧ (c.ssthresh < pc.ssthresh ∨ pc.ssthresh ≤ 2 * c.smss) ∧
      c.cwnd ≤ (if cubicOn (tr.take i) then c.ssthresh else max (pc.cwnd / 2) c.smss) ∧
      c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a p) c.smss) ∧
  PendingRttSamplesOkWith cookie a tr ∧
  (∀ i ti, tr[i]? = some (.timerExpired ti) → userTimeoutExpiredAt a (tr.take i) ti = true →
    i + 2 < tr.length) ∧
  (∀ i ti, tr[i]? = some (.wire (.closed ti .timeout)) →
    userTimeoutExpiredAt a (tr.take i) ti = true →
    ∃ k tk, tr[k]? = some (.report tk .userTimeout) ∧
      (inResponse tr i k = true ∨
        ∃ j te, j < i ∧ tr[j]? = some (.timerExpired te) ∧
          inResponse tr j i = true ∧ inResponse tr j k = true))

theorem endpoint_snoc_close_early_core 
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (e : Entry M)
    (he_kind : e = .user t .close ∨ e = .wire (.closed t .userClose) ∨ e = .report t .closing)
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    (hno_other : NoPendingOther cfg a tr cookie)
    (htime : ∀ x ∈ tr, x.time ≤ t)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [e])))
    (hre_pres : ∀ j < tr.length, (∀ t0, tr[j]? ≠ some (.wire (.closed t0 .userClose))) →
      reactionEnd (tr ++ [e]) j = reactionEnd tr j)
    (huser_ok : e = .user t .close →
      connectionLive a tr reopened = true ∧ tr.any Entry.closeCall = false)
    (hclose_ok : e = .wire (.closed t .userClose) →
      ∃ j, tr.length = j + 1 ∧ tr[j]? = some (.user t .close) ∧
        connectionLive a (tr.take j) reopened = true ∧
        (∀ i ti, i < j → tr[i]? = some (.user ti .close) →
          connectionLive a (tr.take i) reopened = true →
          (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
          i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length)))
    (hclose_call_pre : e = .user t .close →
      ∀ i ti, tr[i]? = some (.user ti .close) →
        connectionLive a (tr.take i) reopened = true →
        (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
        i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length))
    (hrep_ok : e = .report t .closing →
      ∃ j, tr.length = j + 2 ∧ tr[j]? = some (.user t .close) ∧
        tr[j + 1]? = some (.wire (.closed t .userClose)) ∧
        (phase a (proj (tr.take j)) = .start ∨ phase a (proj (tr.take j)) = .synSent) ∧
        0 < queued a (tr.take j) ∧
        (∀ i ti, i < j → tr[i]? = some (.user ti .close) →
          connectionLive a (tr.take i) reopened = true →
          (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
          i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length)))
    (hno_abort : e = .wire (.closed t .userClose) → tr.any Entry.abortCall = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [e]) reopened offer handed cookie := by
  set tr' := tr ++ [e]
  have he_time : e.time = t := by rcases he_kind with rfl | rfl | rfl <;> rfl
  have htxs_eq : txs (proj tr') = txs (proj tr) := by
    rcases he_kind with rfl | rfl | rfl
    · rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user, TcpLayerTopCloseUserRfc.txs_snoc_closeRequested]
    · rw [proj_snoc_closed, txs_snoc_closed]
    · rw [proj_snoc_report]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by
    rcases he_kind with rfl | rfl | rfl
    · rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user, TcpLayerTopCloseUserRfc.rxs_snoc_closeRequested]
    · rw [proj_snoc_closed, rxs_snoc_closed]
    · rw [proj_snoc_report]
  have hne_sent : ∀ x m, e ≠ .sent x m := by rcases he_kind with rfl | rfl | rfl <;> intro _ _ h <;> cases h
  have hne_recv : ∀ x m, e ≠ .received x m := by rcases he_kind with rfl | rfl | rfl <;> intro _ _ h <;> cases h
  have hne_ref : ∀ t0 c er, e ≠ .refused t0 c er := by rcases he_kind with rfl | rfl | rfl <;> intro _ _ _ h <;> cases h
  have hne_tim : ∀ t0, e ≠ .timerExpired t0 := by rcases he_kind with rfl | rfl | rfl <;> intro _ h <;> cases h
  have hne_rtt : ∀ t0 r, e ≠ .rtt t0 r := by rcases he_kind with rfl | rfl | rfl <;> intro _ _ h <;> cases h
  have hne_cong : ∀ t0 c, e ≠ .congestion t0 c := by rcases he_kind with rfl | rfl | rfl <;> intro _ _ h <;> cases h
  have hne_cwnd : ∀ t0, e ≠ .wire (.cwndReduced t0) := by rcases he_kind with rfl | rfl | rfl <;> intro _ h <;> cases h
  have hne_icmp : ∀ t0 ie, e ≠ .icmp t0 ie := by rcases he_kind with rfl | rfl | rfl <;> intro _ _ h <;> cases h
  have hne_loss : ∀ t0 y, e ≠ .lossDetected t0 y := by rcases he_kind with rfl | rfl | rfl <;> intro _ _ h <;> cases h
  have hne_cl_ab : ∀ t0, e ≠ .wire (.closed t0 .abort) := by rcases he_kind with rfl | rfl | rfl <;> intro _ h <;> cases h
  have hne_cl_to : ∀ t0 c, (c = .timeout ∨ c = .toListenTimeout) → e ≠ .wire (.closed t0 c) := by
    intro t0 c hc; rcases he_kind with rfl | rfl | rfl <;> rcases hc with rfl | rfl <;> intro h <;> cases h
  have hne_cl_fin : ∀ t0 c, (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff) → e ≠ .wire (.closed t0 c) := by
    intro t0 c hc; rcases he_kind with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> intro h <;> cases h
  obtain ⟨hShape, hTimes, hCfgV, hTsNew, _,
    hRttClr, hRetTim, hTimRes, hRttSamp, hRttPer,
    hR1, hR2, hTimCl, hKeepA,
    hCongRec, hCaPer, hCwndB, hEceTim, hEcnResp, hCwndRed,
    hClRep, hUrgRep, hSndUrg, hWinUpd, hUserState,
    hOpen, hPush, ⟨hIcmp, hIcmpPmtu⟩, hIpFields, hLossRec, hLocAddr, hRetRoute,
    hSendData, hSendAfter, hFinAfter, hAbortCall, hRecvData,
    hAbortClose, hRefused, hCloseCall, hLossDet, hSynReq, hUserTim, hRepSound,
    hTsOffer, hChallenge, hIsn⟩ := htr
  obtain ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoR2, hNoLoss1, hNoRepairs,
    hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩ := hno_other
  refine ⟨?_, ?_, hCfgV, hTsNew, hvalid',
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- ShapeOk
  · intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact hShape x h
    · rcases he_kind with rfl | rfl | rfl <;> trivial
  -- EntryTimesOk
  · intro i j hij x y hi hj
    by_cases hjlt : j < tr.length
    · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      exact hTimes i j hij x y hi hj
    · have hjeq : j = tr.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
      subst hjeq
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi
      have hy : y = e := (Option.some.inj (by simpa [tr'] using hj)).symm
      subst hy; rw [he_time]
      exact htime x (List.mem_of_getElem? hi)
  -- RttClearOk, RetransmitTimingOk
  · exact forall_prefixes_snoc hRttClr (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  · exact forall_prefixes_snoc hRetTim (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- TimeoutResendOk
  · intro i j ti hij hi hout
    dsimp only
    intro x m hj hsack hmid huna hne_data hret z hz
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hout hsack
    rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at huna
    rw [take_snoc_le tr e (by omega)] at hret hz
    have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = [] :=
      fun k hik hkj r m' hk => hmid k hik hkj r m' (by rwa [getElem?_snoc_lt (by omega)])
    obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
      hTimRes i j ti hij hi hout x m hj hsack hmid' huna hne_data hret z hz
    exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
      by rwa [take_snoc_le tr e (by omega)], hocc⟩
  -- RttSamplesOk
  · intro k tk r hk
    have hklt := lt_of_getElem?_snoc_ne hk (hne_rtt tk r).symm
    rw [getElem?_snoc_lt hklt] at hk
    obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hsrc⟩ := hRttSamp k tk r hk
    refine ⟨j, x, m, hjk, by rwa [take_snoc_le tr e (by omega)],
      by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], ?_⟩
    rcases hsrc with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ |
      ⟨hts_on, hticks⟩
    · exact Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], hr,
        by rwa [take_snoc_le tr e (by omega)]⟩
    · exact Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], hticks⟩
  -- RttPerRttOk
  · intro i j s n x m hij _ hi hj hck hss honce hout hsampling
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hss honce
    rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
    have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
    obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hck hss honce hout hsamp
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, hik, by rwa [hre_pres j hjlt (fun _ h => by rw [hj] at h; cases h)], tk, r,
      by rwa [getElem?_snoc_lt hklt]⟩
  -- R1Ok
  · exact r1Ok_snoc_nonSend cfg a tr e hne_sent hR1
  -- R2Ok
  · exact hR2.snoc_nonSend hne_sent hNoR2
  -- TimeoutCloseOk
  · intro i ti c hc hi
    have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_to ti c hc).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)]
    rcases hTimCl i ti c hc hi with
      ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
    · have hjlt : j < i := lt_of_inResponse' hir
      left
      refine ⟨j, te, y, r2, by rwa [inResponse_snoc_le tr e (by omega)],
        by rwa [getElem?_snoc_lt (by omega)], ?_⟩
      rw [take_snoc_le tr e (by omega)]
      exact ⟨hpa, heo, hr2, hreach, hsyn⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  -- KeepAliveOk
  · exact forall_prefixes_snoc hKeepA (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- CongestionRecordsOk
  · refine ⟨forall_prefixes_snoc hCongRec.1 (by rcases he_kind with rfl | rfl | rfl <;> trivial),
      fun i ti hi hest hcs heo hprobe j x m hij hj hss hdata => ?_,
      fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
      fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hest hcs heo hprobe
      rw [take_snoc_le tr e (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
        hCongRec.2.1 i ti hi hest hcs heo hprobe j x m hij hj hss hdata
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
      rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hpc hss
      rw [take_snoc_le tr e (by omega : i + 1 ≤ tr.length)] at hcap
      obtain ⟨a, tk, cv, hik, hkj, ha⟩ :=
        hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
      exact ⟨a, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
  -- CaPerRttOk
  · intro i j s n x m hij hi hj hss hout
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hss
    rw [TcpLayerAckStay.ackStay_append hjlt] at hout
    have hre_eq := hre_pres j hjlt (fun _ h => by rw [hj] at h; cases h)
    have hre_le := reactionEnd_le_length tr hjlt
    have hhi_lt : reactionEnd tr j - 1 < tr.length := by
      have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
      omega
    dsimp only
    rw [hre_eq, maxSmssInRange_snoc_lt tr e hhi_lt]
    simp only [tr', List.length_append, List.length_singleton]
    rw [range_filter_snoc (by simp; omega)]
    refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPer i j s n x m hij hi hj hss hout)
    apply List.map_congr_left
    intro k hk
    have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
    rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
  -- CwndBoundOk
  · exact forall_prefixes_snoc hCwndB (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- EceTimerOk
  · refine ⟨fun i x m hi hact hece hecn hred c hcn hcwnd j s n hij hj hnew => ?_,
      fun i x m hi hact hece hecn hred c hcn hcwnd k tk hik hk hmid => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hecn hred hcn
      rw [take_snoc_le tr e (by omega)] at hnew
      obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
        hEceTim.1 i x m hi hact hece hecn hred c hcn hcwnd j s n hij hj hnew
      refine ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], ?_⟩
      unfold rtoAtReaction at hle ⊢
      rw [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h),
        take_snoc_le tr e (reactionEnd_le_length tr hilt)]
      exact hle
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      have hklt := ecnHoldExpiry_snoc_lt hk (by rcases he_kind with rfl | rfl | rfl <;> rfl)
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
      rw [take_snoc_le tr e (by omega)] at hecn hred hcn
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (e'.ecnHoldExpiry? = none) :=
        fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
      have hle := hEceTim.2 i x m hi hact hece hecn hred c hcn hcwnd k tk hik hk hmid'
      unfold rtoAtReaction at hle ⊢
      rw [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h),
        take_snoc_le tr e (reactionEnd_le_length tr hilt)]
      exact hle
  -- EcnResponseOk
  · intro i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hne_data
    have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hest hecn hcn hred
    rw [take_snoc_le tr e (by omega)] at hss
    obtain ⟨k, tk, c, hik, hkj, hk, h1, h2⟩ :=
      hEcnResp i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hne_data
    exact ⟨k, tk, c, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
      by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
  -- CwndReducedOk
  · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
      fun i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp => ?_,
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
      rw [take_snoc_le tr e (by omega)] at hest hect hflight hprobe
      rw [take_snoc_le tr e (by omega)] at hnd hnp
      obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp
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
      have hi1 := hNoReset i x m hi hact
      obtain ⟨k, tk, hir, hk⟩ := (hClRep i hi1).1 x m hi hact
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
        by rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]; exact hk⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_fin ti cl hfin).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hi1 := hNoClosed i ti cl hi hfin
      obtain ⟨k, tk, hir, hk⟩ := (hClRep i hi1).2 ti cl hi hfin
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
    exact ⟨k, tk, n, hik, by rwa [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)],
      by rwa [getElem?_snoc_lt hklt], hn⟩
  -- SendUrgentOk
  · exact forall_prefixes_snoc hSndUrg (by rcases he_kind with rfl | rfl | rfl <;> trivial)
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
  · refine forall_prefixes_snoc hUserState ?_
    rcases he_kind with rfl | rfl | rfl
    · obtain ⟨hlv, hnc⟩ := huser_ok rfl
      exact ⟨hlv, fun ⟨hc, _⟩ => by rw [hnc] at hc; cases hc⟩
    · trivial
    · trivial
  -- OpenOk
  · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
    · by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi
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
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        have heq : e = .user ti ci := Option.some.inj (by simpa [tr'] using hi)
        rcases he_kind with rfl | rfl | rfl <;> cases heq
        exact ⟨(fun _ h => by rcases h with ⟨_, _, h⟩ | h <;> cases h),
          (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
      exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
  -- PushOk
  · intro hnf; exact forall_prefixes_snoc (hPush hnf) (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- IcmpOk
  · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩, ?_⟩
    · by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi; exact hIcmp.1 i ti ci hi
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        rcases he_kind with rfl | rfl | rfl <;> simp [tr'] at hi
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
      rw [getElem?_snoc_lt hilt] at hi
      refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
      · rw [take_snoc_le tr e (by omega)] at hinf hron
        have hi1 := hNoIcmp i ti ie hi hsoft hinf hron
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
        · have hklt := lt_of_getElem?_snoc_ne hk (hne_cl_ab tk).symm
          have hi1 : i + 1 < tr.length := by omega
          rw [getElem?_snoc_lt hklt] at hk
          have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
            fun j hij hjk => by
              obtain ⟨t', r, hj⟩ := hrep j hij hjk
              exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
          exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
    · exact hIcmpPmtu.append_neutral [e]
        (fun idx ti ie => by rcases he_kind with rfl | rfl | rfl <;> cases idx <;> simp)
        (fun idx ti lim => by rcases he_kind with rfl | rfl | rfl <;> cases idx <;> simp)
  -- IpFieldsOk
  · exact forall_prefixes_snoc hIpFields (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- LossRecoveryOk
  · refine ⟨fun i ti y hi _ hep => ?_, ?_,
      fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
      fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
      fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hr hlen7 => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · exact recoveryRoundOk_snoc_nonSend hLossRec.2.1 hne_sent
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      have hklt := lt_of_getElem?_snoc_ne hk (hne_cong tk cv).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
      rw [take_snoc_le tr e (by omega)] at hrep
      rw [take_snoc_le tr e (by omega)] at hcub hpc
      rw [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)] at hrek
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
        | congestion _ c' =>
          intro hre pc' hpc'
          exact hm (by rw [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)]; exact hre) pc'
            (by rwa [take_snoc_le tr e (by omega)])
        | _ => exact hm
      exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
    · have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x' m').symm
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      have hi'lt : i' < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hi'lt] at hi'; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hrep
      rw [take_snoc_le tr e (by omega)] at hss
      rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
      have hre_eq := hre_pres j hjlt (fun _ h => by rw [hj] at h; cases h)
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
           | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ k →
               ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro k hik hkh e' hk
        have hm := hmid k hik hkh e' (by rwa [getElem?_snoc_lt (by omega)])
        cases e' with
        | congestion _ c' =>
          intro hre pc' hpc'
          exact hm (by rw [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)]; exact hre) pc'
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
      exact ⟨k, tk, cv, pc, hik, by rwa [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)],
        by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_sent s n).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hss hep hr
      refine Nat.le_trans (Nat.le_of_eq (minRttWindowCount_snoc_noStreamSend hilt ?_))
        (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hr hlen7)
      intro s0 n0 h0
      exact absurd h0 (hne_sent s0 n0)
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
  · exact forall_prefixes_snoc hSendData (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  · exact forall_prefixes_snoc hSendAfter (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  · exact forall_prefixes_snoc hFinAfter (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  · refine forall_prefixes_snoc hAbortCall ?_
    rcases he_kind with rfl | rfl | rfl
    · intro _; trivial
    · intro hab; rw [hno_abort rfl] at hab; cases hab
    · intro _; trivial
  · exact forall_prefixes_snoc hRecvData (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- AbortCloseOk
  · intro i ti hi
    have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_ab ti).symm
    rw [getElem?_snoc_lt hilt] at hi
    rcases hAbortClose i ti hi with
      ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
      ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩ | ⟨cfg', hcfg', hka⟩
    · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [getElem?_snoc_lt (by omega)], hrec,
        by rw [htxs_eq]; exact ht1, by rw [hrxs_eq]; exact hr1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [getElem?_snoc_lt (by omega)], hhard,
        by rwa [take_snoc_le tr e (by omega)]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩))))
    · have hjl := TcpProtoSpec.lt_of_inResponse hji
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,
        by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)]⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cfg', hcfg',
        keepAliveAbortCause_append_right (hlt := by omega) hka⟩)))))
  -- RefusedOk
  · exact forall_prefixes_snoc hRefused (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- CloseCallOk
  · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
    · by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        rcases he_kind with rfl | rfl | rfl
        · simp [tr'] at hi
        · obtain ⟨j, hlen, hj, hlv, -⟩ := hclose_ok rfl
          exact ⟨j, t, hlen, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr _ (by omega)]⟩
        · simp [tr'] at hi
    · by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
        rcases he_kind with rfl | rfl | rfl
        · obtain ⟨hi1, hi2⟩ := hclose_call_pre rfl i ti hi hlv hph
          refine ⟨fun _ => ?_, fun hq _ => ?_⟩
          · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
            have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
          · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
            have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
        · obtain ⟨j, hlen, hj, -, hpre⟩ := hclose_ok rfl
          by_cases hij : i < j
          · obtain ⟨hi1, hi2⟩ := hpre i ti hij hi hlv hph
            refine ⟨fun _ => ?_, fun hq _ => ?_⟩
            · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
              have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
              exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
            · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
              have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
              exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
          · have heqj : i = j := by omega
            subst heqj
            refine ⟨fun _ => ⟨tr.length, t, ?_, by simp [tr']⟩, fun _ h2 => by simp [tr'] at h2; omega⟩
            rw [hlen]; exact inResponse_next tr' i
        · obtain ⟨j, hlen, hj, hj1, -, -, hpre⟩ := hrep_ok rfl
          by_cases hij : i < j
          · obtain ⟨hi1, hi2⟩ := hpre i ti hij hi hlv hph
            refine ⟨fun _ => ?_, fun hq _ => ?_⟩
            · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
              have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
              exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
            · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
              have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
              exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
          · by_cases heqj : i = j
            · subst heqj
              refine ⟨fun _ => ⟨i + 1, t, inResponse_next tr' i, by rw [getElem?_snoc_lt (by omega)]; exact hj1⟩,
                fun _ _ => ⟨i + 2, t, ?_, by simp [tr', hlen]⟩⟩
              unfold inResponse
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
              refine ⟨by omega, fun k hk => ?_⟩
              by_cases hki : k ≤ i
              · exact Or.inl hki
              · have hk1 : k = i + 1 := by omega
                subst hk1
                right
                rw [getElem?_snoc_lt (by omega), hj1]
                rfl
            · have hi1 : i = j + 1 := by omega
              subst hi1; rw [hj1] at hi; cases hi
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        exact ⟨fun h1 => by simp [tr'] at h1, fun _ h2 => by simp [tr'] at h2⟩
  -- LossDetectedOk, SynRequiresOpenOk
  · exact forall_prefixes_snoc hLossDet (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  · exact forall_prefixes_snoc hSynReq (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- UserTimeoutOk
  · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      have hi2 := hNoUtExp i ti hi hexp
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
    by_cases hilt : i < tr.length
    · rw [getElem?_snoc_lt hilt] at hi
      have hrs := hRepSound i ti r hi
      cases r with
      | closedNormally =>
        obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
        have hji := lt_of_inResponse' hir
        exact ⟨j, tc, cl, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hfin⟩
      | aborted =>
        rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
          ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
        · have hji := lt_of_inResponse' hir
          exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], hact⟩
        · have hji := lt_of_inResponse' hir
          exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)
        · have hji := lt_of_inResponse' hir
          exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩))
        · have hji := lt_of_inResponse' hir
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)))
        · have hji := lt_of_inResponse' hir
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)))
      | refused =>
        obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
        have hji := lt_of_inResponse' hir
        exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | closing =>
        obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
        have hji := lt_of_inResponse' hir
        exact ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
      | urgent n =>
        obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
        exact ⟨j, x, m, hji, by rwa [hre_pres j (by omega) (fun _ h => by rw [hj] at h; cases h)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          uOff, by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      | icmp ipv6 typ code =>
        obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
        have hji := lt_of_inResponse' hir
        exact ⟨j, t0, ie, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], h1, h2, h3, h4,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | excessiveRetransmission =>
        rw [take_snoc_le tr e (by omega)]; exact hrs
      | userTimeout =>
        rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
        · have hji := lt_of_inResponse' hir
          exact Or.inl ⟨j, te, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
        · have hji := lt_of_inResponse' hir
          exact Or.inr ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      | abandoned n =>
        rcases hrs with ⟨j, x, m, hir, hj, hact, hposq, hleq⟩ |
            ⟨j, tc, c, hir, hj, hc, hposq, hleq⟩
        · have hji := lt_of_inResponse' hir
          exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], hact,
            by rwa [take_snoc_le tr e (by omega)],
            by rwa [take_snoc_le tr e (by omega)]⟩
        · have hji := lt_of_inResponse' hir
          exact Or.inr ⟨j, tc, c, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], hc,
            by rwa [take_snoc_le tr e (by omega)],
            by rwa [take_snoc_le tr e (by omega)]⟩
    · have hieq : i = tr.length := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
      subst hieq
      rcases he_kind with rfl | rfl | rfl
      · simp [tr'] at hi
      · simp [tr'] at hi
      · have hreq : (Entry.report t .closing : Entry M) = .report ti r :=
          Option.some.inj (by simpa [tr'] using hi)
        cases hreq
        obtain ⟨j, hlen, hj, hj1, hph, hq, -⟩ := hrep_ok rfl
        refine ⟨j, t, ?_, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr _ (by omega)], by rwa [take_snoc_le tr _ (by omega)]⟩
        unfold inResponse
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
        refine ⟨by omega, fun k hk => ?_⟩
        by_cases hkj : k ≤ j
        · exact Or.inl hkj
        · have hk1 : k = j + 1 := by omega
          subst hk1
          right
          rw [getElem?_snoc_lt (by omega), hj1]
          rfl
  · exact timestampOfferOkWith_snoc (fun _ _ h => absurd h (hne_sent _ _))
      (fun _ _ h => absurd h (hne_recv _ _)) hTsOffer
  · exact hChallenge.snoc_nonReceive hne_recv
  · exact ⟨hIsn.1.snoc_nonSend hne_sent,
      hIsn.2.snoc (by rcases he_kind with rfl | rfl | rfl <;> intro _ same <;> cases same)⟩


end EndpointCloseEarlyInternal

end TcpLayerTopCloseUserRfc2
