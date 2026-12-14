import TcpLayer.Lemmas.Recoverable.EndpointFinish.EndpointTraceUntimedSnocReportAfterClose
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

section EndpointFinish
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim
variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}


/-- Appending `.sent (abortTx net pair (sndState a (proj tr)).nxt t) (abortMore cfg tr pair)`
after `.reclaimed t` preserves `EndpointTraceUntimed` and `NoPendingEndpointObligations`! -/
theorem endpointTraceUntimed_and_noPending_snoc_abortRst
    (net : Network) (pair : Pair Address) (hnet : network pair = some net)
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) (t : Nat) (j_recl : Nat)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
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
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.sent tx m]) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a (tr ++ [.sent tx m]) reopened (cookie := cookie) := by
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
    · intro i j s n x n' hij _ hi hj hck hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x n').symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss honce
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x n' hij hi hj hck hss honce hout hsamp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
    · intro i j x n z n' y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid
      by_cases hjlt : j < tr.length
      · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hss1
        rw [take_snoc_le tr e (by omega)] at hss2 hnsa hreach hpa
        have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
            streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
          fun k hik hkj w o hk hsw =>
            hmid k hik hkj w o (by rwa [getElem?_snoc_lt (by omega)])
              (by rwa [take_snoc_le tr e (by omega)])
        obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j x n z n' y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid'
        refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_snoc_lt (by omega)]⟩, r1Report_of_take_eq (take_snoc_le tr e (Nat.le_of_lt hjlt)).symm hrep⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        rw [hss_false] at hss2; cases hss2
    · apply hR2.snoc_nonStream _ hNoR2
      intro z n same
      cases same
      exact hss_false _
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
        fun i s n ep r hi hss hep hmin hlen7 => ?_⟩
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
          show minRttWindowCount a (tr ++ [e]) i s.t r ≤ _
          rw [minRttWindowCount_snoc_noStreamSend hilt (fun s' n' h => by
            simp only [e, Entry.sent.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact hss_false _)]
          exact hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin hlen7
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
        ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩ | ⟨cfg', hcfg', hka⟩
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
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,
          by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cfg', hcfg',
          keepAliveAbortCause_append_right (hlt := by omega) hka⟩)))))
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
    · refine timestampOfferOkWith_snoc (fun _ _ h => ?_) (fun _ _ h => by cases h) hTsOffer
      cases h
      show tx.seg.isSynAck = false
      simp only [Segment.isSynAck, hsyn_false, Bool.false_and]
    · exact hChallenge.snoc_nonReceive hne_recv
    · refine ⟨?_, hIsn.2.snoc (fun _ same => nomatch same)⟩
      intro handed ck fresh pe hpe
      rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with old | rfl
      · exact hIsn.1 handed ck fresh pe old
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
    · intro i j s n x n' hij hi hj hck hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x n').symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss honce
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x n' hij hi hj hck hss honce hout hsamp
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
