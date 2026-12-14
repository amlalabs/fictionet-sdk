import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Reclaim.EndpointTraceUntimedAndNoPendingSnocReclaimOrAbort
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.AbortSeg
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Cookie.NoRebuilt

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

section EndpointFinish
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim


/-! # TcpLayerTopRecoverable: endpoint finishing: EndpointTraceUntimed and no pending obligations after a normal close, a report or an abort RST -/

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- Appending `.wire (.closed t cause)` for `cause = .finished ∨ cause = .timeWaitDone ∨ cause = .handOff`
preserves `EndpointTraceUntimed` (and leaves only the single `hNoClosed` obligation
at `tr.length`, immediately discharged by `.report t .closedNormally`). -/
theorem endpointTraceUntimed_snoc_closed_normal
   {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (t : Nat) (cause : CloseCause) (hc : cause = .finished ∨ cause = .timeWaitDone ∨ cause = .handOff)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hno_abort : tr.any Entry.abortCall = false)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.wire (.closed t cause)]))) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t cause)]) reopened staleOffer handedOff cookie := by
  let e : Entry Message := .wire (.closed t cause)
  let tr' := tr ++ [e]
  have hnr : e.isReaction = false := rfl
  have htxs_eq : txs (proj tr') = txs (proj tr) := by
    rw [proj_snoc_closed, txs_snoc_closed]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by
    rw [proj_snoc_closed, rxs_snoc_closed]
  have hne_abort : ∀ t0, e ≠ .wire (.closed t0 .abort) := by
    intro t0 h0; rcases hc with rfl | rfl | rfl <;> simp [e] at h0
  have hne_to : ∀ t0 c, (c = .timeout ∨ c = .toListenTimeout) → e ≠ .wire (.closed t0 c) := by
    intro t0 c hct h0; rcases hc with rfl | rfl | rfl <;> (rcases hct with rfl | rfl <;> simp [e] at h0)
  have hne_uc : ∀ t0, e ≠ .wire (.closed t0 .userClose) := by
    intro t0 h0; rcases hc with rfl | rfl | rfl <;> simp [e] at h0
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
  · intro i j s n x m hij _ hi hj hck hss honce hout hsampling
    have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
    rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hss honce
    rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
    have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
    obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hck hss honce hout hsamp
    have hklt := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
  · exact r1Ok_snoc_nonSend cfg a tr e (by intro x m; simp [e]) hR1
  · exact hR2.snoc_nonSend (by intro x m; simp [e]) hNoR2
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
    rw [TcpLayerAckStay.ackStay_append hjlt] at hout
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
      fun i s n ep r hi hss hep hmin hlen7 => ?_⟩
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
      rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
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
      refine Nat.le_trans (Nat.le_of_eq (minRttWindowCount_snoc_noStreamSend hilt ?_))
        (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin hlen7)
      intro s0 n0 h0
      cases h0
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
      rcases hrs with ⟨j, x, m, hir, hj, hact, hposq, hleq⟩ |
          ⟨j, tc, c, hir, hj, hc, hposq, hleq⟩
      · have hji := lt_of_inResponse hir
        exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
      · have hji := lt_of_inResponse hir
        exact Or.inr ⟨j, tc, c, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hc,
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
  · exact timestampOfferOkWith_snoc (fun _ _ h => by cases h) (fun _ _ h => by cases h) hTsOffer
  · exact hChallenge.snoc_nonReceive (fun _ _ h => by simp [e] at h)
  · exact ⟨hIsn.1.snoc_nonSend (fun _ _ h => by simp [e] at h),
      hIsn.2.snoc (by rcases hc with rfl | rfl | rfl <;> simp [e])⟩


end EndpointFinish
end TcpLayerTopRecoverable
