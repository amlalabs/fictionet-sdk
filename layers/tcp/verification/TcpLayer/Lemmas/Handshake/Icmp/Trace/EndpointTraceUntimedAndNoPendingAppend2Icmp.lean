import TcpProtoSpec.Progress
import TcpProtoSpec.WireRoundTrip
import RfcFormTcpHost
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Handshake.Icmp.Trace.ValidTraceUntimedSnocClosedAbort
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpTrace

theorem endpointTraceUntimed_and_noPending_append2_icmp
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (ie : IcmpError M) (closeRole : Option Bool) (e2 : Entry M)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (he2_kind : e2 = .report t (.icmp ie.ipv6 ie.type ie.code) ∨
      e2 = .wire (.closed t (icmpCloseCause closeRole)) ∨
      (∃ pc smss', congestionNow tr = some pc ∧ ie.sourceQuench = false ∧ ie.soft = false ∧
        e2 = .congestion t { pc with smss := smss' }) ∨
      (∃ limit, ie.soft = false ∧ e2 = .wire (.pathMtuReduced t limit)))
    (hvalid2 : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.icmp t ie, e2])))
    (htxs_eq : txs (proj (tr ++ [.icmp t ie, e2])) = txs (proj tr))
    (hrxs_eq : rxs (proj (tr ++ [.icmp t ie, e2])) = rxs (proj tr))
    (hrep_case : e2 = .report t (.icmp ie.ipv6 ie.type ie.code) →
      ie.sourceQuench = false ∧ ie.seqInFlight a (proj tr) = true)
    (habort_case : e2 = .wire (.closed t (icmpCloseCause closeRole)) →
      ie.hard = true ∧ ie.seqInFlight a (proj tr) = true)
    (hnoabort : ∀ passive, closeRole = some passive → tr.any Entry.abortCall = false)
    (hcong_smss : ∀ (pc : CongestionVars) (smss' : Nat), congestionNow tr = some pc →
      e2 = .congestion t { pc with smss := smss' } →
      smss' ≤ smssCap (cfgOf secret) net a (tr ++ [.icmp t ie]) ∧
      (smss' ≤ pc.smss ∨ pathConfirmedSinceRecord (tr ++ [.icmp t ie]) = true))
    (pmtu : IcmpPathMtuOk (cfgOf secret) a (tr ++ [.icmp t ie, e2])) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.icmp t ie, e2]) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a (tr ++ [.icmp t ie, e2]) reopened (cookie := cookie) := by
  let e1 : Entry M := .icmp t ie
  let tr' : List (Entry M) := tr ++ [e1, e2]
  have hnr1 : e1.isReaction = false := rfl
  have he1_time : e1.time = t := rfl
  have he2_time : e2.time = t := by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hne_sent : ∀ x m, e1 ≠ .sent x m ∧ e2 ≠ .sent x m := fun x m =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_recv : ∀ x m, e1 ≠ .received x m ∧ e2 ≠ .received x m := fun x m =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_user : ∀ ti c, e1 ≠ .user ti c ∧ e2 ≠ .user ti c := fun ti c =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_timer : ∀ ti, e1 ≠ .timerExpired ti ∧ e2 ≠ .timerExpired ti := fun ti =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_loss : ∀ ti y, e1 ≠ .lossDetected ti y ∧ e2 ≠ .lossDetected ti y := fun ti y =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_rtt : ∀ ti r, e1 ≠ .rtt ti r ∧ e2 ≠ .rtt ti r := fun ti r =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_cwnd : ∀ ti, e1 ≠ .wire (.cwndReduced ti) ∧ e2 ≠ .wire (.cwndReduced ti) := fun ti =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_cl_fin : ∀ ti cl, (cl = .finished ∨ cl = .timeWaitDone ∨ cl = .handOff) →
      e1 ≠ .wire (.closed ti cl) ∧ e2 ≠ .wire (.closed ti cl) := fun ti cl hcl =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by
      rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · intro h; cases h
      · rcases hcl with rfl | rfl | rfl <;> cases closeRole <;> (intro h; cases h)
      · intro h; cases h
      · intro h; cases h)⟩
  have hne_cl_to : ∀ ti c, (c = .timeout ∨ c = .toListenTimeout) →
      e1 ≠ .wire (.closed ti c) ∧ e2 ≠ .wire (.closed ti c) := fun ti c hc =>
    ⟨(by dsimp only [e1]; intro h; cases h),
     (by
      rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · rcases hc with rfl | rfl <;> (intro h; cases h)
      · rcases hc with rfl | rfl <;> cases closeRole <;> (intro h; cases h)
      · rcases hc with rfl | rfl <;> (intro h; cases h)
      · rcases hc with rfl | rfl <;> (intro h; cases h))⟩
  have hcong_tr1 : congestionNow (tr ++ [e1]) = congestionNow tr := by
    unfold congestionNow; rw [List.reverse_append, List.filterMap_append]; rfl
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, ⟨hIcmp, _⟩, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  constructor
  · refine ⟨?_, ?_, hCfgV, hTsEq, hvalid2,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro x hx
      rw [List.mem_append, List.mem_cons, List.mem_singleton] at hx
      rcases hx with h | rfl | rfl
      · exact hShape x h
      · trivial
      · rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
    -- EntryTimesOk
    · intro i j hij x y hx hy
      have hjlen : j < tr.length + 2 := by
        have := (List.getElem?_eq_some_iff.mp hy).1; simpa [tr'] using this
      by_cases hjlt : j < tr.length
      · rw [getElem?_append2_lt (by omega)] at hx
        rw [getElem?_append2_lt hjlt] at hy
        exact hTimes i j hij x y hx hy
      · have hy_t : y.time = t := by
          by_cases hj1 : j = tr.length
          · subst hj1; rw [getElem?_append2_eq1] at hy; cases hy; exact he1_time
          · have hj2 : j = tr.length + 1 := by omega
            subst hj2; rw [getElem?_append2_eq2] at hy; cases hy; exact he2_time
        rw [hy_t]
        by_cases hilt : i < tr.length
        · rw [getElem?_append2_lt hilt] at hx
          exact ht x (List.mem_of_getElem? hx)
        · have hi1 : i = tr.length := by omega
          subst hi1; rw [getElem?_append2_eq1] at hx; cases hx
          exact Nat.le_refl t
    -- RttClearOk
    · exact forall_prefixes_append2 hRttClear trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- RetransmitTimingOk
    · exact forall_prefixes_append2 hRetxTim trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- TimeoutResendOk
    · intro i j t0 hij hi hne
      dsimp only
      intro x m hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_append2_ne hj (hne_sent x m).1.symm (hne_sent x m).2.symm
      have hilt : i < tr.length := by omega
      rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
      rw [take_append2_le tr e1 e2 (by omega)] at hne hsack
      rw [take_append2_le tr e1 e2 (by omega), take_append2_le tr e1 e2 (by omega)] at hlt
      rw [take_append2_le tr e1 e2 (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_append2_lt (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne x m hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_append2_lt (by omega)],
        by rwa [take_append2_le tr e1 e2 (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_append2_ne hk (hne_rtt tk r).1.symm (hne_rtt tk r).2.symm
      rw [getElem?_append2_lt hklt] at hk
      obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, x, m, hjk, by rwa [take_append2_le tr e1 e2 (by omega)],
        by rwa [take_append2_le tr e1 e2 (by omega)],
        by rwa [take_append2_le tr e1 e2 (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
      · left
        exact ⟨i, s, n, hij, by rwa [getElem?_append2_lt (by omega)],
          by rwa [take_append2_le tr e1 e2 (by omega)],
          by rwa [take_append2_le tr e1 e2 (by omega)], hr,
          by rwa [take_append2_le tr e1 e2 (by omega)]⟩
      · right
        exact ⟨by rwa [take_append2_le tr e1 e2 (by omega)], hticks⟩
    -- RttPerRttOk
    · intro i j s n x m hij _ hi hj hck hss honce hout hsampling
      have hjlt := lt_of_getElem?_append2_ne hj (hne_recv x m).1.symm (hne_recv x m).2.symm
      have hilt : i < tr.length := by omega
      rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
      rw [take_append2_le tr e1 e2 (by omega)] at hss
      rw [take_append2_le tr e1 e2 (by omega)] at honce
      rw [take_append2_le tr e1 e2 (by omega), take_append2_le tr e1 e2 (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e1, e2] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj (Or.inl rfl) hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hjlt], tk, r,
        by rwa [getElem?_append2_lt hklt]⟩
    -- R1Ok
    · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid
      have hjlt := lt_of_getElem?_append2_ne hj (hne_sent z n).1.symm (hne_sent z n).2.symm
      have hilt : i < tr.length := by omega
      rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
      rw [take_append2_le tr e1 e2 (by omega)] at hss1
      rw [take_append2_le tr e1 e2 (by omega)] at hss2 hnsa hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
          streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
        fun k hik hkj w o hk hsw =>
          hmid k hik hkj w o (by rwa [getElem?_append2_lt (by omega)])
            (by rwa [take_append2_le tr e1 e2 (by omega)])
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_append2_lt (by omega)]⟩, r1Report_of_take_eq (take_append2_le tr e1 e2 (Nat.le_of_lt hjlt)).symm hrep⟩
    -- R2Ok
    · have responded : NoPendingR2Timeout cfg a (tr ++ [e1]) := by
        intro i ti seen y oldest r2 threshold reached unanswered
        have before : i < tr.length := by
          by_contra outside
          have bound := (List.getElem?_eq_some_iff.mp seen).1
          simp only [List.length_append, List.length_singleton] at bound
          obtain rfl : i = tr.length := by omega
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at seen
          exact (hne_timer ti).1 (Option.some.inj seen)
        rw [List.getElem?_append_left before] at seen
        rw [List.take_append_of_le_length before.le] at oldest threshold reached unanswered
        have response := hNoR2 i ti seen y oldest r2 threshold reached unanswered
        simp only [List.length_append, List.length_singleton]
        omega
      have first := hR2.snoc_nonSend (e := e1) (fun x m => (hne_sent x m).1) hNoR2
      simpa only [List.append_assoc, List.singleton_append] using
        first.snoc_nonSend (e := e2) (fun x m => (hne_sent x m).2) responded
    -- TimeoutCloseOk
    · intro i ti c hc hi
      have hilt := lt_of_getElem?_append2_ne hi (hne_cl_to ti c hc).1.symm (hne_cl_to ti c hc).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)]
      rcases hTimClose i ti c hc hi with
        ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
      · have hjlt : j < i := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
          by rwa [getElem?_append2_lt (by omega)], ?_⟩
        rw [take_append2_le tr e1 e2 (by omega)]
        exact ⟨hpa, heo, hr2, hreach, hsyn⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    -- KeepAliveOk
    · exact forall_prefixes_append2 hKeepAlive trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- CongestionRecordsOk
    · refine ⟨forall_prefixes_append2 hCongRec.1 trivial (by
          rcases he2_kind with rfl | rfl | ⟨pc, smss', hpc, hnq, _, rfl⟩ | ⟨_, _, rfl⟩
          · trivial
          · trivial
          · dsimp only [CongestionStepOk]
            rw [hcong_tr1, hpc]
            have hlt : lastTrigger (tr ++ [e1]) = some ((tr ++ [e1]).length - 1, e1) :=
              lastTrigger_of_getLast (by simp) hnr1
            rw [hlt]
            have hdrop : (tr ++ [e1]).drop ((tr ++ [e1]).length - 1 + 1) = [] :=
              List.drop_eq_nil_of_le (by simp)
            have hp1 : proj (tr ++ [e1]) = proj tr := by
              unfold proj; simp [e1, List.filterMap_append, Entry.event?]
            simp [hdrop, e1, hnq, hp1]
            exact hcong_smss pc smss' hpc rfl
          · trivial),
        fun i ti hi hest hcs heo hprobe j x m hij hj hss hdata => ?_,
        fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
        fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent x m).1.symm (hne_sent x m).2.symm
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hest hcs heo hprobe
        rw [take_append2_le tr e1 e2 (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
          hCongRec.2.1 i ti hi hest hcs heo hprobe j x m hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append2_lt (by omega)], hcwnd,
          fun hnr => by
            rw [take_append2_le tr e1 e2 (by omega)] at hnr ⊢
            exact hss2 hnr⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent s n).1.symm (hne_sent s n).2.symm
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hacks hrec hlep hpc
        rw [take_append2_le tr e1 e2 (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
          hCongRec.2.2.1 i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append2_lt (by omega)], hle⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent s n).1.symm (hne_sent s n).2.symm
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi
        rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hpc hss
        rw [take_append2_le tr e1 e2 (by omega : i + 1 ≤ tr.length)] at hcap
        obtain ⟨k, tk, cv, hik, hkj, hk⟩ :=
          hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append2_lt (by omega)]⟩
    -- CaPerRttOk
    · intro i j s n x m hij hi hj hss hout
      have hjlt := lt_of_getElem?_append2_ne hj (hne_recv x m).1.symm (hne_recv x m).2.symm
      have hilt : i < tr.length := by omega
      rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
      rw [take_append2_le tr e1 e2 (by omega)] at hss
      rw [TcpLayerAckStay.ackStay_congr (tr := tr) (fun k hk => take_append2_le tr e1 e2 (by omega))] at hout
      have hre_eq := reactionEnd_append2_nonReaction tr e1 e2 hnr1 hjlt
      have hre_le := reactionEnd_le_length tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      dsimp only
      rw [hre_eq, maxSmssInRange_append2_lt tr e1 e2 hhi_lt]
      simp only [tr', List.length_append, List.length_cons, List.length_nil]
      rw [range_filter_append2 (by simp; omega) (by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x m hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_append2_lt hklt, take_append2_le tr e1 e2 (by omega)]
    -- CwndBoundOk
    · exact forall_prefixes_append2 hCwndBnd trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- EceTimerOk
    · refine ⟨fun i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent s n).1.symm (hne_sent s n).2.symm
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hmay hred hcv
        rw [take_append2_le tr e1 e2 (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append2_lt (by omega)],
          by rwa [rtoAtReaction_append2_nonReaction cfg.rto a tr e1 e2 hnr1 hilt]⟩
      · obtain ⟨w, hw, hexpiry⟩ := Option.bind_eq_some_iff.mp hk
        have hne1 : w ≠ e1 := by
          rintro rfl
          cases hexpiry
        have hne2 : w ≠ e2 := by
          rintro rfl
          rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
            cases hexpiry
        have hklt := lt_of_getElem?_append2_ne hw hne1 hne2
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hklt] at hk
        rw [take_append2_le tr e1 e2 (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (e'.ecnHoldExpiry? = none) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_append2_lt (by omega)])
        rw [rtoAtReaction_append2_nonReaction cfg.rto a tr e1 e2 hnr1 hilt]
        exact hEceTim.2 i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    -- EcnResponseOk
    · intro i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_append2_ne hj (hne_sent s n).1.symm (hne_sent s n).2.symm
      have hilt : i < tr.length := by omega
      rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
      rw [take_append2_le tr e1 e2 (by omega)] at hest hmay hcv hred
      rw [take_append2_le tr e1 e2 (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append2_lt (by omega)],
        by rwa [take_append2_le tr e1 e2 (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp => ?_,
        fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent x m).1.symm (hne_sent x m).2.symm
        by_cases hilt : i < tr.length
        · rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
          rw [take_append2_le tr e1 e2 (by omega)] at hcv hrec hect
          rw [take_append2_le tr e1 e2 (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [getElem?_append2_lt (by omega)]⟩
        · exfalso
          have hlen : i < tr.length + 2 := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
          by_cases h1 : i = tr.length
          · subst h1; rw [getElem?_append2_eq1] at hi; cases hi
          · have h2 : i = tr.length + 1 := by omega
            subst h2; rw [getElem?_append2_eq2] at hi
            rcases he2_kind with rfl | rfl | ⟨pc0, smss', hpc0, _, _, rfl⟩ | ⟨_, _, rfl⟩
            · cases hi
            · cases hi
            · obtain ⟨rfl, rfl⟩ := Entry.congestion.inj (Option.some.inj hi)
              have htk : tr'.take (tr.length + 1) = tr ++ [e1] := by
                simp only [tr', List.take_append]; simp
              rw [htk, hcong_tr1, hpc0] at hcv
              obtain rfl := Option.some.inj hcv
              exact Nat.lt_irrefl _ hlt.1
            · cases hi
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent x m).1.symm (hne_sent x m).2.symm
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hest hect hflight hprobe
        rw [take_append2_le tr e1 e2 (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append2_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent s n).1.symm (hne_sent s n).2.symm
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hest hmay hect hcv hred
        rw [take_append2_le tr e1 e2 (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append2_lt (by omega)]⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_cwnd ti).1.symm (hne_cwnd ti).2.symm
        rw [getElem?_append2_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_append2_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_append2_lt (by omega)],
            by rwa [take_append2_le tr e1 e2 (by omega)], hlt, by rwa [take_append2_le tr e1 e2 (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_append2_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_append2_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rwa [getElem?_append2_lt (by omega)], h1, h2,
            by rwa [take_append2_le tr e1 e2 (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
        rw [getElem?_append2_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i x m hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append2_le tr e1 e2 (by omega)], by rw [getElem?_append2_lt hklt, take_append2_le tr e1 e2 (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_cl_fin ti cl hfin).1.symm (hne_cl_fin ti cl hfin).2.symm
        rw [getElem?_append2_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append2_le tr e1 e2 (by omega)], by rwa [getElem?_append2_lt hklt]⟩
    -- UrgentReportOk
    · intro i x m hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
        by rwa [getElem?_append2_lt hklt], hn⟩
    -- SendUrgentOk
    · exact forall_prefixes_append2 hSendUrg trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- WindowUpdateBackedOk
    · intro i x m hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_append2_ne hi (hne_sent x m).1.symm (hne_sent x m).2.symm
      have hjlt : j < tr.length := by omega
      rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
      rw [take_append2_le tr e1 e2 (by omega)] at hba hwu hall ⊢
      rw [take_append2_le tr e1 e2 (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_append2_lt (by omega)])
      exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    -- UserCallsStateOk
    · exact forall_prefixes_append2 hUserState trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_user ti ci).1.symm (hne_user ti ci).2.symm
        rw [getElem?_append2_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
          · rw [List.mem_append, List.mem_cons, List.mem_singleton] at hx
            rcases hx with h | h | h
            · exact hs x m h
            · exact absurd h.symm (hne_sent x m).1
            · exact absurd h.symm (hne_sent x m).2
          · rw [List.mem_append, List.mem_cons, List.mem_singleton] at hx
            rcases hx with h | h | h
            · exact hr x m h
            · exact absurd h.symm (hne_recv x m).1
            · exact absurd h.symm (hne_recv x m).2
        · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent x m).1.symm (hne_sent x m).2.symm
          rw [getElem?_append2_lt hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_append2_lt (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_append2_lt (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_append2_lt hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent x m).1.symm (hne_sent x m).2.symm
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_append2_lt (by omega)]⟩
    -- PushOk
    · intro hnf; exact forall_prefixes_append2 (hPush hnf) trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- IcmpOk and IcmpPathMtuOk
    · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie' hi _ => ?_⟩, pmtu⟩
      · by_cases hilt : i < tr.length
        · rw [getElem?_append2_lt hilt] at hi; exact hIcmp.1 i ti ci hi
        · have hlen : i < tr.length + 2 := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
          by_cases h1 : i = tr.length
          · subst h1; rw [getElem?_append2_eq1] at hi; cases hi
          · have h2 : i = tr.length + 1 := by omega
            subst h2; rw [getElem?_append2_eq2] at hi
            rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
            · have hnq := (hrep_case rfl).1
              simp only [Option.some.injEq, Entry.report.injEq, Report.icmp.injEq] at hi
              rcases hi with ⟨-, hv6, ht4, -⟩
              unfold IcmpError.sourceQuench at hnq
              simp [hv6, ht4] at hnq
            · cases hi
            · cases hi
            · cases hi
      · by_cases hilt : i < tr.length
        · rw [getElem?_append2_lt hilt] at hi
          refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
          · rw [take_append2_le tr e1 e2 (by omega)] at hinf hron
            have hi1 : i + 1 < tr.length := hNoIcmp i ti ie' hi hsoft hinf hron
            obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie' hi hi1).1 hsoft hinf hron
            exact ⟨t', by rwa [getElem?_append2_lt hi1]⟩
          · refine ⟨fun x m hk hrst => ?_, fun tk hk => ?_⟩
            · have hklt := lt_of_getElem?_append2_ne hk (hne_sent x m).1.symm (hne_sent x m).2.symm
              have hi1 : i + 1 < tr.length := by omega
              rw [getElem?_append2_lt hklt] at hk
              rw [take_append2_le tr e1 e2 (by omega)]
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [getElem?_append2_lt (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie' hi hi1).2 hsoft k hik hrep').1 x m hk hrst
            · by_cases hklt : k < tr.length
              · have hi1 : i + 1 < tr.length := by omega
                rw [getElem?_append2_lt hklt] at hk
                have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                  fun j hij hjk => by
                    obtain ⟨t', r, hj⟩ := hrep j hij hjk
                    exact ⟨t', r, by rwa [getElem?_append2_lt (by omega)] at hj⟩
                exact ((hIcmp.2 i ti ie' hi hi1).2 hsoft k hik hrep').2 tk hk
              · have hkeq : k = tr.length + 1 := by
                  have hlen : k < tr.length + 2 := by
                    have := (List.getElem?_eq_some_iff.mp hk).1; simpa [tr'] using this
                  by_cases hk1 : k = tr.length
                  · subst hk1; rw [getElem?_append2_eq1] at hk; cases hk
                  · omega
                subst hkeq
                obtain ⟨t', r, hrep_e1⟩ := hrep tr.length hilt (Nat.lt_succ_self _)
                rw [getElem?_append2_eq1] at hrep_e1
                cases hrep_e1
        · have h1 : i = tr.length := by
            have hlen : i < tr.length + 2 := by
              have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
            by_cases h2 : i = tr.length + 1
            · subst h2; rw [getElem?_append2_eq2] at hi
              rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hi
            · omega
          subst h1; rw [getElem?_append2_eq1] at hi
          obtain ⟨rfl, rfl⟩ := Entry.icmp.inj (Option.some.inj hi)
          rcases he2_kind with rfl | rfl | ⟨_, _, _, _, hns, rfl⟩ | ⟨_, hns, rfl⟩
          · refine ⟨fun _ _ _ => ⟨t, getElem?_append2_eq2 tr e1 _⟩, fun _ k hik _ => ?_⟩
            refine ⟨fun x m hk _ => ?_, fun tk hk => ?_⟩
            · have hklt := lt_of_getElem?_append2_ne hk (hne_sent x m).1.symm (hne_sent x m).2.symm
              omega
            · have hlen : k < tr.length + 2 := by
                have := (List.getElem?_eq_some_iff.mp hk).1; simpa [tr'] using this
              have hk2 : k = tr.length + 1 := by omega
              subst hk2; rw [getElem?_append2_eq2] at hk; cases hk
          · have hns : ie.soft = false := icmp_hard_implies_not_soft (habort_case rfl).1
            exact ⟨(fun hs => by rw [hns] at hs; cases hs), (fun hs => by rw [hns] at hs; cases hs)⟩
          · exact ⟨(fun hs => by rw [hns] at hs; cases hs), (fun hs => by rw [hns] at hs; cases hs)⟩
          · exact ⟨(fun hs => by rw [hns] at hs; cases hs), (fun hs => by rw [hns] at hs; cases hs)⟩
    -- IpFieldsOk
    · exact forall_prefixes_append2 hIpFields trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hmin hlen7 => ?_⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_loss ti y).1.symm (hne_loss ti y).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
          by rwa [getElem?_append2_lt hklt], hle⟩
      · rw [show tr ++ [e1, e2] = (tr ++ [e1]) ++ [e2] by simp]
        exact recoveryRoundOk_snoc_nonSend
          (recoveryRoundOk_snoc_nonSend hLossRec.2.1 (fun x m => (hne_sent x m).1))
          (fun x m => (hne_sent x m).2)
      · have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
          by rwa [getElem?_append2_lt hklt], hle⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
        by_cases hklt : k < tr.length
        · rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hklt] at hk
          rw [take_append2_le tr e1 e2 (by omega)] at hrep
          rw [take_append2_le tr e1 e2 (by omega)] at hcub hpc
          rw [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt] at hrek
          have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
              (match e' with
               | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
               | .congestion _ c' =>
                   reactionEnd tr i ≤ j →
                   ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
               | _ => True) := by
            intro j hij hjk e' hj
            have hm := hmid j hij hjk e' (by rwa [getElem?_append2_lt (by omega)])
            cases e' with
            | lossDetected _ _ | timerExpired _ => exact hm
            | congestion _ c' =>
              intro hre pc' hpc'
              rw [← reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt] at hre
              exact hm hre pc' (by rwa [take_append2_le tr e1 e2 (by omega)])
            | _ => trivial
          exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
        · have hlen : k < tr.length + 2 := by
            have := (List.getElem?_eq_some_iff.mp hk).1; simpa [tr'] using this
          by_cases hk1 : k = tr.length
          · subst hk1; rw [getElem?_append2_eq1] at hk; cases hk
          · have hk2 : k = tr.length + 1 := by omega
            subst hk2; rw [getElem?_append2_eq2] at hk
            rcases he2_kind with rfl | rfl | ⟨pc0, smss', hpc0, _, _, rfl⟩ | ⟨_, _, rfl⟩
            · cases hk
            · cases hk
            · obtain ⟨rfl, rfl⟩ := Entry.congestion.inj (Option.some.inj hk)
              have htk : tr'.take (tr.length + 1) = tr ++ [e1] := by
                simp only [tr', List.take_append]; simp
              rw [htk, hcong_tr1, hpc0] at hpc
              obtain rfl := Option.some.inj hpc
              exact Nat.le_add_right _ _
            · cases hk
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_recv x' m').1.symm (hne_recv x' m').2.symm
        have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
        have hi'lt : i' < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hi'lt] at hi'; rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hrep
        rw [take_append2_le tr e1 e2 (by omega)] at hss
        rw [TcpLayerAckStay.ackStay_congr (tr := tr) (fun k hk => take_append2_le tr e1 e2 (by omega))] at hout
        have hre_eq := reactionEnd_append2_nonReaction tr e1 e2 hnr1 hjlt
        have hre_le := reactionEnd_le_length tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre_eq] at hmid ⊢
        rw [maxSmssInRange_append2_lt tr e1 e2 hhi_lt]
        simp only [tr', List.length_append, List.length_cons, List.length_nil]
        rw [range_filter_append2 (by simp; omega) (by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have hm := hmid k hik hkh e' (by rwa [getElem?_append2_lt (by omega)])
          cases e' with
          | lossDetected _ _ | timerExpired _ => exact hm
          | congestion _ c' =>
            intro hre pc' hpc'
            rw [← reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt] at hre
            exact hm hre pc' (by rwa [take_append2_le tr e1 e2 (by omega)])
          | _ => trivial
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_append2_lt hklt, take_append2_le tr e1 e2 (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_append2_ne hi (hne_loss ti y).1.symm (hne_loss ti y).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
          by rwa [getElem?_append2_lt hklt], hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_sent s n).1.symm (hne_sent s n).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hss hep hmin
        refine Nat.le_trans (Nat.le_of_eq (minRttWindowCount_append_noSend hilt ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin hlen7)
        intro w hw s0 n0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact (hne_sent s0 n0).1
        · exact (hne_sent s0 n0).2
    -- LocalAddressOk
    · intro i j x m hij hj
      have hjlt := lt_of_getElem?_append2_ne hj (hne_sent x m).1.symm (hne_sent x m).2.symm
      have hilt : i < tr.length := by omega
      rw [getElem?_append2_lt hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_append2_lt hilt] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_append2_lt hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro x m hx
      rw [List.mem_append, List.mem_cons, List.mem_singleton] at hx
      rcases hx with h | h | h
      · exact hRetRoute x m h
      · exact absurd h.symm (hne_recv x m).1
      · exact absurd h.symm (hne_recv x m).2
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact forall_prefixes_append2 hSendData trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    · exact forall_prefixes_append2 hSendAfter trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    · exact forall_prefixes_append2 hFinAfter trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    · apply forall_prefixes_append2 hAbortCall (fun _ => trivial)
      intro hp
      rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · trivial
      · cases role : closeRole with
        | none => rfl
        | some passive =>
          simp [List.any_append, Entry.abortCall, hnoabort passive role] at hp
      · trivial
      · trivial
    · exact forall_prefixes_append2 hRecvData trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- AbortCloseOk
    · intro i ti hi
      by_cases hilt : i < tr.length
      · rw [getElem?_append2_lt hilt] at hi
        rcases hAbortClose i ti hi with
          ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
          ⟨j, hji, tj, ie', hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩ | ⟨cfg', hcfg', hka⟩
        · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_append2_lt (by omega)]⟩
        · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [getElem?_append2_lt (by omega)], hrec,
            by rw [htxs_eq]; exact ht1, by rw [hrxs_eq]; exact hr1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie', by rwa [getElem?_append2_lt (by omega)], hhard,
            by rwa [take_append2_le tr e1 e2 (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_append2_lt (by omega)],
            by rwa [take_append2_le tr e1 e2 (by omega), take_append2_le tr e1 e2 (by omega)]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_append2_lt (by omega)]⟩))))
        · have hjl := TcpProtoSpec.lt_of_inResponse hji
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,
            by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [getElem?_append2_lt (by omega)],
            by rwa [take_append2_le tr e1 e2 (by omega)]⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cfg', hcfg',
            keepAliveAbortCause_append_right (hlt := by omega) hka⟩)))))
      · have hlen : i < tr.length + 2 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
        by_cases h1 : i = tr.length
        · subst h1; rw [getElem?_append2_eq1] at hi; cases hi
        · have h2 : i = tr.length + 1 := by omega
          subst h2; rw [getElem?_append2_eq2] at hi
          rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
          · cases hi
          · cases closeRole with
            | none =>
              obtain ⟨hhard, hinf⟩ := habort_case rfl
              exact Or.inr (Or.inr (Or.inl ⟨tr.length, Nat.lt_succ_self _, t, ie,
                getElem?_append2_eq1 tr e1 _, hhard,
                by rw [take_append2_le tr e1 _ (Nat.le_refl _), List.take_length]; exact hinf⟩))
            | some passive => cases hi
          · cases hi
          · cases hi
    -- RefusedOk
    · exact forall_prefixes_append2 hRefused trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have different : Entry.wire (.closed ti .userClose) ≠ e2 := by
          rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
          · intro h; cases h
          · cases closeRole <;> (intro h; cases h)
          · intro h; cases h
          · intro h; cases h
        have hilt := lt_of_getElem?_append2_ne hi (by intro h; cases h) different
        rw [getElem?_append2_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_append2_lt (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)]⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_user ti .close).1.symm (hne_user ti .close).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append2_le tr e1 e2 (by omega)], by rwa [getElem?_append2_lt hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append2_le tr e1 e2 (by omega)], by rwa [getElem?_append2_lt hklt]⟩
    -- LossDetectedOk, SynRequiresOpenOk
    · exact forall_prefixes_append2 hLossDet trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    · exact forall_prefixes_append2 hSynReq trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_timer ti).1.symm (hne_timer ti).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hexp
        have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append2_le tr e1 e2 (by omega)], by rwa [getElem?_append2_lt hklt],
            fun j hij hjk x m => by rw [getElem?_append2_lt (by omega)]; exact hns j hij hjk x m⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append2_le tr e1 e2 (by omega)], by rwa [getElem?_append2_lt hklt]⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_cl_to ti .timeout (Or.inl rfl)).1.symm
          (hne_cl_to ti .timeout (Or.inl rfl)).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [getElem?_append2_lt hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_append2_le tr e1 e2 (by omega)])
        · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append2_lt (by omega)],
            by rwa [inResponse_append2_le tr e1 e2 (by omega)],
            by rwa [inResponse_append2_le tr e1 e2 (by omega)]⟩
    -- ReportSoundOk
    · intro i ti r hi
      by_cases hilt : i < tr.length
      · rw [getElem?_append2_lt hilt] at hi
        have hrs := hRepSound i ti r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tc, cl, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
            by rwa [getElem?_append2_lt (by omega)], hfin⟩
        | aborted =>
          rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
            ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x, m, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)], hact⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)]⟩)
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)]⟩))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)]⟩)))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)]⟩)))
        | refused =>
          obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
            by rwa [getElem?_append2_lt (by omega)], hact,
            by rwa [take_append2_le tr e1 e2 (by omega)]⟩
        | closing =>
          obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tu, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
            by rwa [getElem?_append2_lt (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)],
            by rwa [take_append2_le tr e1 e2 (by omega)]⟩
        | urgent n =>
          obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
          exact ⟨j, x, m, hji, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 (by omega)],
            by rwa [getElem?_append2_lt (by omega)], hact,
            by rwa [take_append2_le tr e1 e2 (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)],
            uOff, by rwa [take_append2_le tr e1 e2 (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)],
            by rwa [take_append2_le tr e1 e2 (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)]⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, t0, ie', hir, hj, h1, h2, h3, h4, h5⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, t0, ie', by rwa [inResponse_append2_le tr e1 e2 (by omega)],
            by rwa [getElem?_append2_lt (by omega)], h1, h2, h3, h4,
            by rwa [take_append2_le tr e1 e2 (by omega)]⟩
        | excessiveRetransmission =>
          rw [take_append2_le tr e1 e2 (by omega)]; exact hrs
        | userTimeout =>
          rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, te, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)]⟩
        | abandoned n =>
          rcases hrs with ⟨j, x, m, hir, hj, hact, hposq, hleq⟩ |
              ⟨j, tc, c, hir, hj, hc, hposq, hleq⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x, m, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)], hact,
              by rwa [take_append2_le tr e1 e2 (by omega)],
              by rwa [take_append2_le tr e1 e2 (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, c, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)], hc,
              by rwa [take_append2_le tr e1 e2 (by omega)],
              by rwa [take_append2_le tr e1 e2 (by omega)]⟩
      · have hlen : i < tr.length + 2 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
        by_cases h1 : i = tr.length
        · subst h1; rw [getElem?_append2_eq1] at hi; cases hi
        · have h2 : i = tr.length + 1 := by omega
          subst h2; rw [getElem?_append2_eq2] at hi
          rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
          · obtain ⟨rfl, rfl⟩ := Entry.report.inj (Option.some.inj hi)
            obtain ⟨hnq, hinf⟩ := hrep_case rfl
            exact ⟨tr.length, t, ie, inResponse_next tr' tr.length,
              getElem?_append2_eq1 tr e1 _, rfl, rfl, rfl, hnq,
              by rw [take_append2_le tr e1 _ (Nat.le_refl _), List.take_length]; exact hinf⟩
          · cases hi
          · cases hi
          · cases hi
    -- ListenSynAckTsOk
    · refine timestampOfferOkWith_append (fun e he => ?_) hTsOffer
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      · exact ⟨fun x m h => absurd h (hne_sent x m).2, fun x m => (hne_recv x m).2⟩
    · rw [show tr ++ [e1, e2] = (tr ++ [e1]) ++ [e2] by simp]
      exact (hChallenge.snoc_nonReceive (fun x m => (hne_recv x m).1)).snoc_nonReceive
        (fun x m => (hne_recv x m).2)
    · rw [show tr ++ [e1, e2] = (tr ++ [e1]) ++ [e2] by simp]
      refine ⟨(hIsn.1.snoc_nonSend (fun x m => (hne_sent x m).1)).snoc_nonSend
        (fun x m => (hne_sent x m).2), (hIsn.2.snoc ?_).snoc ?_⟩
      · dsimp only [e1]
        intro _ same
        cases same
      · intro time same
        rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
        · cases same
        · cases closeRole <;> cases same
        · cases same
        · cases same
  -- NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x m hi hact
      have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
      rw [getElem?_append2_lt hilt] at hi
      have := hNoReset i x m hi hact
      simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_append2_ne hi (hne_cl_fin ti cl hfin).1.symm (hne_cl_fin ti cl hfin).2.symm
      rw [getElem?_append2_lt hilt] at hi
      have := hNoClosed i ti cl hi hfin
      simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
    · intro i x m hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
        by rwa [getElem?_append2_lt hklt], hn⟩
    · intro i ti ie' hi hsoft hinf hron
      by_cases hilt : i < tr.length
      · rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hinf hron
        have := hNoIcmp i ti ie' hi hsoft hinf hron
        simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
      · have hlen : i < tr.length + 2 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
        by_cases h1 : i = tr.length
        · subst h1; simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
        · have h2 : i = tr.length + 1 := by omega
          subst h2; rw [getElem?_append2_eq2] at hi
          rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hi
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_append2_ne hi (hne_user ti .close).1.symm (hne_user ti .close).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [tr', List.length_append, List.length_cons, List.length_nil]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_append2_ne hi (hne_timer ti).1.symm (hne_timer ti).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_append2_ne hi (hne_loss ti y).1.symm (hne_loss ti y).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
        by rwa [getElem?_append2_lt hklt], hle⟩
    · intro i x m hi hrep
      have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
        by rwa [getElem?_append2_lt hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_append2_ne hi (hne_loss ti y).1.symm (hne_loss ti y).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
        by rwa [getElem?_append2_lt hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n x m hij hi hj hck hss honce hout hsampling
      have hjlt := lt_of_getElem?_append2_ne hj (hne_recv x m).1.symm (hne_recv x m).2.symm
      have hilt : i < tr.length := by omega
      rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
      rw [take_append2_le tr e1 e2 (by omega)] at hss
      rw [take_append2_le tr e1 e2 (by omega)] at honce
      rw [take_append2_le tr e1 e2 (by omega), take_append2_le tr e1 e2 (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e1, e2] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hck hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hjlt], tk, r,
        by rwa [getElem?_append2_lt hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_append2_ne hi (hne_timer ti).1.symm (hne_timer ti).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hexp
      have := hNoUtExp i ti hi hexp
      simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_append2_ne hi (hne_cl_to ti .timeout (Or.inl rfl)).1.symm
        (hne_cl_to ti .timeout (Or.inl rfl)).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_append2_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_append2_le tr e1 e2 (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append2_lt (by omega)],
          by rwa [inResponse_append2_le tr e1 e2 (by omega)],
          by rwa [inResponse_append2_le tr e1 e2 (by omega)]⟩

end TcpLayerTopHandshakeIcmpTrace
