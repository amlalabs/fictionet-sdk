import TcpLayerTopHandshakeReclaim
import TcpLayerTopHandshakeIcmpTrace
import TcpLayerTopDataRfcReactTrace
import TcpLayerTopDataGeneralGoReactCongNoPending

/-! # SYN-SENT abort for a SYN,ACK that leaves no send room: the record's log

RFC 9293 §3.10.7.3, SYN-SENT, fourth check, with the named rule of
`TcpProtoSpec.noSendRoom` (§3.7.1): a `<SYN,ACK>` with an acceptable ACK whose
effective send MSS would be zero is answered with a reset, and the connection
is aborted in response to it (`TcpProtoSpec.synSentNoRoomAbort`, the last cause
of `AbortCloseOk`).

* `endpointTraceUntimed_and_noPending_snoc_reclaim_or_noRoomAbort`: appending
  `.wire (.closed t .abort)` whose cause is a received segment `x` it answers
  (`inResponse`) with `synSentNoRoomAbort`, and no ICMP after `x`, keeps
  `EndpointTraceUntimed` and `NoPendingEndpointObligations` (the reclaim form
  of `TcpLayerTopHandshakeReclaim` with this cause).
-/

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentZeroMssTrace

private theorem range_filter_snoc {n : Nat} {p : Nat → Bool} (hlast : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]
  simp [hlast]

private theorem forall_prefixes_snoc {α : Type} {P : List α × α → Prop} {xs : List α} {e : α}
    (hxs : ∀ pe ∈ prefixes xs, P pe) (he : P (xs, e)) :
    ∀ pe ∈ prefixes (xs ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact hxs pe h
  · exact he

private theorem lt_of_inResponse {M : Type} {tr : List (Entry M)} {j i : Nat}
    (h : inResponse tr j i = true) : j < i := by
  unfold inResponse at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- Appending `e = .reclaimed t`, or `e = .wire (.closed t .abort)` whose cause is
a received segment it answers with `synSentNoRoomAbort` (no ICMP after it),
preserves `EndpointTraceUntimed` and `NoPendingEndpointObligations`. -/
theorem endpointTraceUntimed_and_noPending_snoc_reclaim_or_noRoomAbort
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (e : Entry M)
    (he_kind : e = .reclaimed t ∨ e = .wire (.closed t .abort))
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [e])))
    (habort_close : e = .wire (.closed t .abort) →
      ∃ j_recl < tr.length, (∃ xr mr, tr[j_recl]? = some (.received xr mr) ∧
          inResponse (tr ++ [e]) j_recl tr.length = true ∧
          synSentNoRoomAbort a (proj (tr.take j_recl)) xr) ∧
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
      rcases hsrc with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts_on, hticks⟩
      · left
        refine ⟨i, s, n, hij, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], hr, ?_⟩
        rw [take_snoc_le tr e (by omega)]; exact honce
      · right
        exact ⟨by rwa [take_snoc_le tr e (by omega)], hticks⟩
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
    · exact r1Ok_snoc_nonSend cfg a tr e hne_sent hR1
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
      · have hklt := ecnHoldExpiry_snoc_lt hk (by rcases he_kind with rfl | rfl <;> rfl)
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
        rw [take_snoc_le tr e (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (e'.ecnHoldExpiry? = none) :=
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
              · obtain ⟨j_recl, hrecl_lt, ⟨_, _, hrecl_at, -, -⟩, hno_icmp_after⟩ := habort_close rfl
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
        · obtain ⟨j_recl, hrecl_lt, ⟨xr, mr, hrecl_at, hresp, hab⟩, -⟩ := habort_close rfl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j_recl, hresp, xr, mr,
            by rwa [getElem?_snoc_lt hrecl_lt], by rwa [take_snoc_le tr _ (by omega)]⟩))))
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
      | abandoned n =>
        obtain ⟨j, x, m, hir, hj, hact, hrstq, hposq, hleq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact, hrstq,
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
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

/-- After `.received x m` (a SYN,ACK `synSentNoRoomAbort` names) and the reset
`.sent tx more`, the abort close `.wire (.closed t .abort)` and its `.aborted`
report end the incarnation with every untimed fact a closed record keeps. -/
theorem noRoomAbort_close_trace {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr0 : List (Entry M)) (reopened : Bool) (x : Rx) (m : RecvMore) (tx : Tx) (more : SendMore)
    (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr0 ++ [.received x m, .sent tx more]) reopened)
    (hno : NoPendingEndpointObligations cfg a (tr0 ++ [.received x m, .sent tx more]) reopened)
    (ht : ∀ y ∈ tr0 ++ [.received x m, .sent tx more], y.time ≤ t)
    (hab : synSentNoRoomAbort a (proj tr0) x)
    (hne : ended (proj (tr0 ++ [.received x m, .sent tx more])) = false)
    (hnrst : awaitingRstClose (proj (tr0 ++ [.received x m, .sent tx more])) = false)
    (hphase : phase a (proj (tr0 ++ [.received x m, .sent tx more])) = .synSent)
    (hnla : lastAck a (proj (tr0 ++ [.received x m, .sent tx more])) = false)
    (hntw : timeWait a (proj (tr0 ++ [.received x m, .sent tx more])) = false) :
    let tr : List (Entry M) :=
      tr0 ++ [.received x m, .sent tx more, .wire (.closed t .abort), .report t .aborted]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened ∧
    NoPendingEndpointObligations cfg a tr reopened ∧
    ended (proj tr) = true ∧
    owedReplies a (proj tr) = [] ∧
    pendingAbort a (proj tr) = false ∧
    RetransmittedOnExpiry a tr ∧
    ActiveOpenSentOk net a tr := by
  intro tr
  let trB : List (Entry M) := tr0 ++ [.received x m, .sent tx more]
  let trC : List (Entry M) := trB ++ [.wire (.closed t .abort)]
  have hshape : tr = trC ++ [.report t .aborted] := by simp [tr, trC, trB]
  have hlenB : trB.length = tr0.length + 2 := by simp [trB]
  have habort_false : abortMayRst a (proj trB) = false := by
    show abortMayRst a (proj (tr0 ++ [.received x m, .sent tx more])) = false
    unfold abortMayRst synced
    simp [hphase]
  have hvalidC : ValidTraceUntimed cfgOf secret net tolPpm a (proj trC) := by
    rw [proj_snoc_closed]
    exact TcpLayerTopHandshakeIcmpTrace.validTraceUntimed_snoc_closed_abort cfgOf secret net tolPpm
      a (proj trB) t htr.2.2.2.2.1 (entry_time_le_of_proj ht) hne hnrst
      (fun h => by rw [habort_false] at h; cases h)
      (fun ⟨h, _⟩ => by rw [hnla] at h; cases h)
      (fun ⟨h, _⟩ => by rw [hntw] at h; cases h)
  have hjB : trB[tr0.length]? = some (.received x m) := by simp [trB]
  have hresp : inResponse trC tr0.length trB.length = true := by
    rw [hlenB]
    unfold inResponse
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true]
    refine ⟨by omega, fun j hj => ?_⟩
    by_cases hle : j ≤ tr0.length
    · exact Or.inl hle
    · have hjeq : j = tr0.length + 1 := by omega
      subst hjeq
      right
      simp [trC, trB, Entry.input]
  obtain ⟨htrC, hnoC⟩ := endpointTraceUntimed_and_noPending_snoc_reclaim_or_noRoomAbort cfgOf
    secret net tolPpm cfg a trB reopened t (.wire (.closed t .abort)) (Or.inr rfl) htr hno ht
    hvalidC (fun _ => ⟨tr0.length, by omega, ⟨x, m, hjB, hresp, by
        simpa [trB] using hab⟩,
      fun i t0 ie hi hget => by
        have hlt := (List.getElem?_eq_some_iff.mp hget).1
        have hcases : i = tr0.length + 1 := by simp [trB] at hlt; omega
        subst hcases
        simp [trB] at hget⟩)
  have hendC : ended (proj trC) = true := by rw [proj_snoc_closed]; exact ended_snoc_closed _ _ _
  have hprojTr : proj tr = proj trC := by
    rw [hshape]; exact TcpLayerTopCloseUserRfc.proj_snoc_report trC t .aborted
  have hlenC : trC.length = tr0.length + 3 := by simp [trC, trB]
  have hidx : ∀ (e : Entry M) i, trC[i]? = some e →
      (∀ y m', e ≠ .received y m') → (∀ y m', e ≠ .sent y m') → (∀ t' c, e ≠ .wire (.closed t' c)) →
      i < tr0.length := by
    intro e i hget hr hs hc
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    by_contra hge
    have hcases : i = tr0.length ∨ i = tr0.length + 1 ∨ i = tr0.length + 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> simp [trC, trB] at hget <;> subst hget
    · exact hr _ _ rfl
    · exact hs _ _ rfl
    · exact hc _ _ rfl
  have htrTr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened := by
    rw [hshape]
    refine TcpLayerTopDataRfcReactTrace.endpointTraceUntimed_snoc_nonWireReact
      (Or.inr (Or.inr ⟨t, .aborted, rfl⟩)) htrC ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [trC, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact ht y hy
      · exact Nat.le_refl _
    · intro i hi
      rw [hlenC] at hi
      have hieq : i = tr0.length + 2 := by omega
      subst hieq
      refine ⟨fun y m' hget => by simp [trC, trB] at hget, fun t' c hget hc => ?_⟩
      simp [trC, trB] at hget
      obtain ⟨-, rfl⟩ := hget
      rcases hc with hc | hc <;> cases hc
    · intro i t' ic hi hget
      rw [hlenC] at hi
      have hieq : i = tr0.length + 2 := by omega
      subst hieq
      simp [trC, trB] at hget
    · intro i t' hi hget
      rw [hlenC] at hi
      have hieq : i = tr0.length + 2 := by omega
      subst hieq
      simp [trC, trB] at hget
    · intro i t' hget _ _
      have := hidx _ i hget (by intro _ _ h; cases h) (by intro _ _ h; cases h)
        (by intro _ _ h; cases h)
      rw [hlenC]; omega
    · intro i t' hget _
      have := hidx _ i hget (by intro _ _ h; cases h) (by intro _ _ h; cases h)
        (by intro _ _ h; cases h)
      rw [hlenC]; omega
    · intro i t' hi hget
      rw [hlenC] at hi
      have hieq : i = tr0.length + 2 := by omega
      subst hieq
      simp [trC, trB] at hget
    · intro t' r h; cases h
    · intro t' c h; cases h
    · intro t' c h; cases h
    · intro t' c h; cases h
    · intro t' c h; cases h
    · intro t' v6 typ code h; cases h
    · intro t' r h
      obtain ⟨-, rfl⟩ := Entry.report.inj h
      refine Or.inr (Or.inl ⟨trB.length, t, ?_, by simp [trC, trB]⟩)
      rw [show trC.length = trB.length + 1 by simp [trC]]
      exact inResponse_next _ _
  have hnoTr : NoPendingEndpointObligations cfg a tr reopened := by
    rw [hshape]
    exact TcpLayerTopDataGeneralGoReactCong.noPending_snoc_reaction hnoC rfl
  have hend : ended (proj tr) = true := by rw [hprojTr]; exact hendC
  refine ⟨htrTr, hnoTr, hend, ?_, ?_, fun _ _ _ _ _ => Or.inr (Or.inr hend),
    fun _ _ _ _ _ _ _ => Or.inr hend⟩
  · rw [hprojTr, proj_snoc_closed]; exact owedReplies_snoc_closed _ _ _ _
  · rw [hprojTr, proj_snoc_closed]; exact pendingAbort_snoc_closed _ _ _ _

#print axioms endpointTraceUntimed_and_noPending_snoc_reclaim_or_noRoomAbort
#print axioms noRoomAbort_close_trace

end TcpLayerTopHandshakeSynSentZeroMssTrace
