import TcpSerialEquivalence
import TcpProtoSpec.SendStream
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeTickTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakePreEstRxTrace

theorem endpointTraceUntimed_and_noPending_preEst_rx
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (x : Rx) (m : RecvMore) (kind : PreEstRxKind)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x)
    (ht : ∀ e ∈ tr, e.time ≤ x.t)
    (hnest : established a (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hnest' : established a (proj tr ++ [.received x]) = false)
    (hnfin : ourFinSeq (proj tr) = none)
    (hsyn_req :
      (phase a (proj tr) = .start → x.d.action = .process →
        listening tr = true ∨ (reopened = true ∧ tr.all Entry.setting = true) ∨
        activeOpening tr = true) ∧
      ((peerSyn (proj tr)).isNone = true → x.seg.isSyn = true → x.d.action = .process →
        x.d.activeOpen = openedActively tr ∧ x.d.reopen = (reopened && tr.all Entry.setting)))
    (hts_start : phase a (proj tr) = .start → x.seg.isInitialSyn = true → x.d.action = .replyRst →
      x.d.timestampOffer = tsOfferSetting a tr reopened)
    (hnab : tr.any Entry.abortCall = false)
    (huna : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una)
    (hno_adv : ∀ y, outstanding (sndState a (proj tr)) y = true →
      lt32 y (sndState a (proj tr ++ [.received x])).una = false)
    (hloc : m.localAddress = net.localAddress)
    (hrr : x.arrival.returnRoute = none)
    (hact_kind :
      (kind = .resetClose → x.d.action = .reset) ∧
      (kind ≠ .resetClose → x.d.action ≠ .reset))
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.received x])) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ kind.suffix M x m (resetReport a (proj tr))) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a (tr ++ kind.suffix M x m (resetReport a (proj tr))) reopened (cookie := cookie) := by
  let suf := kind.suffix M x m (resetReport a (proj tr))
  let tr' := tr ++ suf
  obtain ⟨tail, hsuf_eq⟩ := preEstRxKind_suffix_head (M := M) x m (resetReport a (proj tr)) kind
  have hnr0 : (Entry.received x m : Entry M).isReaction = false := rfl
  have hmisc := preEstRxKind_not_mem_misc (M := M) x m (resetReport a (proj tr)) kind
  have hproj' : proj tr' = proj tr ++ [.received x] := preEstRxKind_proj tr x m (resetReport a (proj tr)) kind
  have htxs_eq : txs (proj tr') = txs (proj tr) := by rw [hproj', txs_snoc_rx]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) ++ [x] := by rw [hproj', rxs_snoc_rx]
  have hre_eq : ∀ j, j < tr.length → reactionEnd tr' j = reactionEnd tr j := fun j hj => by
    dsimp only [tr', suf]; rw [hsuf_eq]
    exact reactionEnd_append_nonReaction tr (.received x m) tail hnr0 hj
  have hrto_re_eq : ∀ j, j < tr.length → rtoAtReaction cfg.rto a tr' j = rtoAtReaction cfg.rto a tr j := fun j hj => by
    dsimp only [tr', suf]; rw [hsuf_eq]
    exact rtoAtReaction_append_nonReaction cfg.rto a tr (.received x m) tail hnr0 hj
  have hacks_new_f : acksNew a (proj tr) x = false := by
    unfold acksNew; rw [huna]; exact lt32_self_false _
  have hrepairs_f : repairs a tr x = false := by
    unfold repairs
    cases (lossEpisode a tr).1 <;> simp [hacks_new_f]
  have hrx_idx : ∀ i x' m', tr'[i]? = some (.received x' m') →
      i < tr.length ∨ (i = tr.length ∧ x' = x ∧ m' = m) := by
    intro i x' m' hi
    by_cases hilt : i < tr.length
    · exact Or.inl hilt
    · right
      rw [List.getElem?_append_right (by omega)] at hi
      have h0 : i - tr.length = 0 := by
        cases kind with
        | stayLive | toListen =>
          have hlen := (List.getElem?_eq_some_iff.mp hi).1
          simp only [suf, PreEstRxKind.suffix, List.length_cons, List.length_nil] at hlen; omega
        | resetClose =>
          have hlen := (List.getElem?_eq_some_iff.mp hi).1
          simp only [suf, PreEstRxKind.suffix, List.length_cons, List.length_nil] at hlen
          by_cases hz : i - tr.length = 0
          · exact hz
          · have h1 : i - tr.length = 1 := by omega
            rw [h1] at hi; simp [suf, PreEstRxKind.suffix] at hi
      have heq_i : i = tr.length := by omega
      subst heq_i
      rw [h0] at hi
      cases kind <;> simp only [suf, PreEstRxKind.suffix, List.getElem?_cons_zero, Option.some.injEq,
        Entry.received.injEq] at hi <;> exact ⟨rfl, hi.1.symm, hi.2.symm⟩
  have htk_tr : tr'.take tr.length = tr := by
    rw [take_append_le tr suf (Nat.le_refl _), List.take_length]
  have htk_tr1 : proj (tr'.take (tr.length + 1)) = proj tr ++ [.received x] := by
    dsimp only [tr', suf]; rw [hsuf_eq]
    rw [List.take_append, List.take_of_length_le (by omega)]
    simp [proj, List.filterMap_append, Entry.event?, List.filterMap]
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, hIcmp, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hThrottle, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  have hno_cong := congestionNow_none_of_not_established hCongRec hnest
  have htriv_suf : ∀ {P : List (Entry M) × Entry M → Prop},
      (∀ pe ∈ prefixes tr, P pe) →
      (∀ pre, P (pre, .received x m)) →
      (∀ pre, P (pre, .report x.t (resetReport a (proj tr)))) →
      ∀ pe ∈ prefixes (tr ++ suf), P pe := fun {P} hxs h1 h2 =>
    forall_prefixes_append hxs (fun pe hpe => by
      have hmem : pe.2 ∈ suf := by
        have : ∀ (pre xs : List (Entry M)) q, q ∈ prefixesAux pre xs → q.2 ∈ xs := by
          intro pre xs
          induction xs generalizing pre with
          | nil => intro q hq; cases hq
          | cons a rest ih =>
            intro q hq
            simp only [prefixesAux, List.mem_cons] at hq
            rcases hq with rfl | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih _ _ h)
        exact this [] suf pe hpe
      exact preEstRxKind_forall_mem (P := fun e => P (tr ++ pe.1, e)) (h1 _) (h2 _) pe.2 hmem)
  constructor
  · refine ⟨?_, ?_, hCfgV, hTsEq, by rw [hproj']; exact hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro e he
      rw [List.mem_append] at he
      rcases he with h | h
      · exact hShape e h
      · exact preEstRxKind_forall_mem (P := fun z => match z with
          | .wire (.sent _) => False | .wire (.received _) => False | _ => True)
          trivial trivial e h
    -- EntryTimesOk
    · intro i j hij e1 e2 he1 he2
      by_cases hjlt : j < tr.length
      · rw [getElem?_append_lt (by omega)] at he1
        rw [getElem?_append_lt hjlt] at he2
        exact hTimes i j hij e1 e2 he1 he2
      · rw [List.getElem?_append_right (by omega)] at he2
        rw [preEstRxKind_mem_time (List.mem_of_getElem? he2)]
        by_cases hilt : i < tr.length
        · rw [getElem?_append_lt hilt] at he1
          exact ht e1 (List.mem_of_getElem? he1)
        · rw [List.getElem?_append_right (by omega)] at he1
          rw [preEstRxKind_mem_time (List.mem_of_getElem? he1)]
    -- RttClearOk
    · exact htriv_suf hRttClear (fun _ => trivial) (fun _ => trivial)
    -- RetransmitTimingOk
    · exact htriv_suf hRetxTim (fun _ => trivial) (fun _ => trivial)
    -- TimeoutResendOk
    · intro i j t0 hij hi hne
      dsimp only
      intro s ms hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hne hsack
      rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hlt
      rw [take_append_le tr suf (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_append_lt (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne s ms hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_append_lt (by omega)],
        by rwa [take_append_le tr suf (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_append_not_mem hk (hmisc.2.2.2.2.2.2.2.1 tk r)
      rw [getElem?_append_lt hklt] at hk
      obtain ⟨j, x0, m0, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, x0, m0, hjk, by rwa [take_append_le tr suf (by omega)],
        by rwa [take_append_le tr suf (by omega)],
        by rwa [take_append_le tr suf (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
      · left
        exact ⟨i, s, n, hij, by rwa [getElem?_append_lt (by omega)],
          by rwa [take_append_le tr suf (by omega)],
          by rwa [take_append_le tr suf (by omega)], hr,
          by rwa [take_append_le tr suf (by omega)]⟩
      · right
        exact ⟨by rwa [take_append_le tr suf (by omega)], hticks⟩
    -- RttPerRttOk
    · intro i j s n x0 m0 hij _ hi hj hck hss honce hout hsampling
      rcases hrx_idx j x0 m0 hj with hjlt | ⟨rfl, rfl, rfl⟩
      · have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hss
        rw [take_append_le tr suf (by omega)] at honce
        rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hout
        have hsamp := (rttSamplingPossible_append a tr suf i j hjlt).mp hsampling
        obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x0 m0 hij hi hj hck hss honce hout hsamp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, hik, by rwa [hre_eq j hjlt], tk, r, by rwa [getElem?_append_lt hklt]⟩
      · rcases hout with ⟨y, _, hout_y, hlt_y⟩
        rw [htk_tr] at hout_y
        rw [htk_tr1] at hlt_y
        rw [hno_adv y hout_y] at hlt_y; cases hlt_y
    -- R1Ok
    · intro i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 z n)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hss1
      rw [take_append_le tr suf (by omega)] at hss2 hnsa hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
          streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
        fun k hik hkj w o hk hsw =>
          hmid k hik hkj w o (by rwa [getElem?_append_lt (by omega)])
            (by rwa [take_append_le tr suf (by omega)])
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_append_lt (by omega)]⟩, r1Report_of_take_eq (take_append_le tr suf (Nat.le_of_lt hjlt)).symm hrep⟩
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout hsa r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_, ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 z n)
        rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hss hout hsa hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout hsa r2 hr2
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2.1 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hk⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], Or.inl (by rwa [getElem?_append_lt hklt])⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)],
            Or.inr ⟨by rwa [take_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt hklt]⟩⟩
      · exact htriv_suf hR2.2.2 (fun _ => trivial) (fun _ => trivial)
    -- TimeoutCloseOk
    · intro i ti c hc hi
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2.2.2 ti c)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)]
      rcases hTimClose i ti c hc hi with
        ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
      · have hjlt : j < i := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_append_le tr suf (by omega)],
          by rwa [getElem?_append_lt (by omega)], ?_⟩
        rw [take_append_le tr suf (by omega)]
        exact ⟨hpa, heo, hr2, hreach, hsyn⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    -- KeepAliveOk
    · exact htriv_suf hKeepAlive (fun _ => trivial) (fun _ => trivial)
    -- CongestionRecordsOk
    · have received := hCongRec.snoc_nonSend_nonRecord
        (e := Entry.received x m) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      cases kind with
      | stayLive | toListen => exact received
      | resetClose =>
        simpa [PreEstRxKind.suffix, List.append_assoc] using
          received.snoc_nonSend_nonRecord (e := Entry.report x.t (resetReport a (proj tr)))
            (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    -- CaPerRttOk
    · intro i j s n x0 m0 hij hi hj hss hout
      rcases hrx_idx j x0 m0 hj with hjlt | ⟨rfl, rfl, rfl⟩
      · have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hss
        rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
        have hre_j := hre_eq j hjlt
        have hre_le := reactionEnd_le_length tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        dsimp only
        rw [hre_j, maxSmssInRange_append_lt tr suf hhi_lt, List.length_append]
        rw [range_filter_append_false (fun k hk1 _ => by simp; omega)]
        refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x0 m0 hij hi hj hss hout)
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_append_lt hklt, take_append_le tr suf (by omega)]
      · rcases hout with ⟨y, _, hout_y, hlt_y⟩
        have hout_y := hout_y _ hij (Nat.le_refl _)
        rw [htk_tr] at hout_y
        rw [htk_tr1] at hlt_y
        rw [hno_adv y hout_y] at hlt_y; cases hlt_y
    -- CwndBoundOk
    · exact htriv_suf hCwndBnd (fun _ => trivial) (fun _ => trivial)
    -- EceTimerOk
    · refine ⟨fun i x0 m0 hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x0 m0 hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hmay hred hcv
        rw [take_append_le tr suf (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x0 m0 hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)],
          by rwa [hrto_re_eq i hilt]⟩
      · have hilt : i ≤ tr.length := by
          rcases hrx_idx i x0 m0 hi with before | ⟨atHead, _, _⟩ <;> omega
        rw [take_append_le tr suf hilt, hno_cong i] at hcv
        cases hcv
    -- EcnResponseOk
    · intro i x0 m0 pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hest hmay hcv hred
      rw [take_append_le tr suf (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x0 m0 pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append_lt (by omega)],
        by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect hflight hprobe j s ms hij hj hnsyn hnd hnp => ?_,
        fun i x0 m0 pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hcv hrec hect
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hest hect hflight hprobe
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight hprobe j s ms hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hest hmay hect hcv hred
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x0 m0 pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2.2.1 ti)
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_append_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x0, m0, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_append_lt (by omega)],
            by rwa [take_append_le tr suf (by omega)], hlt, by rwa [take_append_le tr suf (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_append_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_append_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x0, m0, by rwa [getElem?_append_lt (by omega)], h1, h2,
            by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun x0 m0 hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
        · rw [getElem?_append_lt hilt] at hi
          have hi1 : i + 1 < tr.length := hNoReset i x0 m0 hi hact
          obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x0 m0 hi hact
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rw [getElem?_append_lt hklt, take_append_le tr suf (by omega)]; exact hk⟩
        · cases kind with
          | resetClose =>
            exact ⟨tr.length + 1, x0.t, inResponse_next tr' tr.length,
              by simp [tr', suf, PreEstRxKind.suffix, List.getElem?_append_right, List.take_left]⟩
          | stayLive | toListen =>
            exact absurd hact (hact_kind.2 (by intro h; cases h))
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2.2.2 ti cl)
        rw [getElem?_append_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
    -- UrgentReportOk
    · intro i x0 m0 hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
      · rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hest hfin huo hcu hup ⊢
        obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x0 m0 hi hact hest hfin uOff huo hcu hup
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, n, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hn⟩
      · rw [htk_tr] at hest
        have hb := phase_synchronized_beq_of_no_fin (a := a) (tr := proj tr ++ [.received x0])
          (by simpa [ourFinSeq, txs, List.filterMap_append, Event.tx?] using hnfin)
        rw [hest, hnest'] at hb; exact absurd hb (by decide)
    -- SendUrgentOk
    · exact htriv_suf hSendUrg (fun _ => trivial) (fun _ => trivial)
    -- WindowUpdateBackedOk
    · intro i s ms hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.1 s ms)
      have hjlt : j < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hba hwu hall ⊢
      rw [take_append_le tr suf (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_append_lt (by omega)])
      exact hWinUpd i s ms hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    -- UserCallsStateOk
    · exact htriv_suf hUserState (fun _ => trivial) (fun _ => trivial)
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j s ms hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 ti ci)
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j s ms hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun s ms hsm => ?_, fun x0 m0 hxm => ?_⟩
          · rw [List.mem_append] at hsm
            rcases hsm with h | h
            · exact hs s ms h
            · exact absurd h (hmisc.1 s ms)
          · rw [List.mem_append] at hxm
            rcases hxm with h | h
            · exact hr x0 m0 h
            · cases kind <;> simp only [suf, PreEstRxKind.suffix, List.mem_cons, List.not_mem_nil, or_false] at h
              · obtain ⟨-, rfl⟩ := Entry.received.inj h; exact hloc.trans hla
              · rcases h with h | h
                · obtain ⟨-, rfl⟩ := Entry.received.inj h; exact hloc.trans hla
                · cases h
              · obtain ⟨-, rfl⟩ := Entry.received.inj h; exact hloc.trans hla
        · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
          rw [getElem?_append_lt hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_append_lt (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j s ms hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_append_lt (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_append_lt hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j s ms hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_append_lt (by omega)]⟩
    -- PushOk
    · intro hnf
      exact htriv_suf (hPush hnf) (fun _ => trivial) (fun _ => trivial)
    -- IcmpOk
    · obtain ⟨hIcmp, hMtu⟩ := hIcmp
      refine ⟨?_, hMtu.append_neutral suf ?_ ?_⟩
      · refine ⟨fun i ti ci hi => ?_, fun i ti ie' hi _ => ?_⟩
        · have hilt : i < tr.length := lt_of_getElem?_append_not_mem hi (by
            cases kind <;> simp [suf, PreEstRxKind.suffix]
            intro _; unfold resetReport; split <;> simp)
          rw [getElem?_append_lt hilt] at hi; exact hIcmp.1 i ti ci hi
        · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.1 ti ie')
          rw [getElem?_append_lt hilt] at hi
          refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
          · rw [take_append_le tr suf (by omega)] at hinf hron
            have hi1 : i + 1 < tr.length := hNoIcmp i ti ie' hi hsoft hinf hron
            obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie' hi hi1).1 hsoft hinf hron
            exact ⟨t', by rwa [getElem?_append_lt hi1]⟩
          · refine ⟨fun s ms hk hrst => ?_, fun tk hk => ?_⟩
            · have hklt := lt_of_getElem?_append_not_mem hk (hmisc.1 s ms)
              have hi1 : i + 1 < tr.length := by omega
              rw [getElem?_append_lt hklt] at hk
              rw [take_append_le tr suf (by omega)]
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [getElem?_append_lt (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie' hi hi1).2 hsoft k hik hrep').1 s ms hk hrst
            · have hklt := lt_of_getElem?_append_not_mem hk (hmisc.2.2.2.2.2.2.2.2.2.2 tk .abort)
              have hi1 : i + 1 < tr.length := by omega
              rw [getElem?_append_lt hklt] at hk
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [getElem?_append_lt (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie' hi hi1).2 hsoft k hik hrep').2 tk hk
      · intro i ti ic hit
        have member := List.mem_of_getElem? hit
        cases kind <;> simp [suf, PreEstRxKind.suffix] at member
      · intro i ti limit hit
        have member := List.mem_of_getElem? hit
        cases kind <;> simp [suf, PreEstRxKind.suffix] at member
    -- IpFieldsOk
    · exact htriv_suf hIpFields (fun _ => trivial) (fun _ => trivial)
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x0 m0 hi hrep _ => ?_, fun i x0 m0 hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x0 m0 hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hmin hlen7 => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hle⟩
      · have received := recoveryRoundOk_snoc_nonSend (e := Entry.received x m)
          hLossRec.2.1 (fun _ _ h => nomatch h)
        cases kind with
        | stayLive | toListen => exact received
        | resetClose =>
          simpa [PreEstRxKind.suffix, List.append_assoc] using
            recoveryRoundOk_snoc_nonSend (e := Entry.report x.t (resetReport a (proj tr)))
              received (fun _ _ h => nomatch h)
      · rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
        · rw [getElem?_append_lt hilt] at hi
          rw [take_append_le tr suf (by omega)] at hrep
          obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x0 m0 hi hrep
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, cv, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hle⟩
        · rw [htk_tr, hrepairs_f] at hrep; cases hrep
      · have hklt := lt_of_getElem?_append_not_mem hk (hmisc.2.2.2.2.2.2.1 tk cv)
        rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
        · rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hklt] at hk
          rw [take_append_le tr suf (by omega)] at hrep
          rw [take_append_le tr suf (by omega)] at hcub hpc
          rw [hre_eq i hilt] at hrek
          have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
              (match e' with
               | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
               | .congestion _ c' =>
                   reactionEnd tr i ≤ j →
                   ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
               | _ => True) := by
            intro j hij hjk e' hj
            have hm := hmid j hij hjk e' (by rwa [getElem?_append_lt (by omega)])
            cases e' with
            | lossDetected _ _ | timerExpired _ => exact hm
            | congestion _ c' =>
              intro hre pc' hpc'
              rw [← hre_eq i hilt] at hre
              exact hm hre pc' (by rwa [take_append_le tr suf (by omega)])
            | _ => trivial
          exact hLossRec.2.2.2.1 i x0 m0 hi hrep k tk cv hrek hk hcub hmid' pc hpc
        · rw [htk_tr, hrepairs_f] at hrep; cases hrep
      · rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
        · rcases hrx_idx j x' m' hj with hjlt | ⟨rfl, rfl, rfl⟩
          · have hi'lt : i' < tr.length := by omega
            rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hi'lt] at hi'; rw [getElem?_append_lt hjlt] at hj
            rw [take_append_le tr suf (by omega)] at hrep
            rw [take_append_le tr suf (by omega)] at hss
            rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
            have hre_j := hre_eq j hjlt
            have hre_le := reactionEnd_le_length tr hjlt
            have hhi_lt : reactionEnd tr j - 1 < tr.length := by
              have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
              omega
            rw [hre_j] at hmid ⊢
            rw [maxSmssInRange_append_lt tr suf hhi_lt, List.length_append]
            rw [range_filter_append_false (fun k hk1 _ => by simp; omega)]
            have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
                (match e' with
                 | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
                 | .congestion _ c' =>
                     reactionEnd tr i ≤ k →
                     ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
                 | _ => True) := by
              intro k hik hkh e' hk
              have hm := hmid k hik hkh e' (by rwa [getElem?_append_lt (by omega)])
              cases e' with
              | lossDetected _ _ | timerExpired _ => exact hm
              | congestion _ c' =>
                intro hre pc' hpc'
                rw [← hre_eq i hilt] at hre
                exact hm hre pc' (by rwa [take_append_le tr suf (by omega)])
              | _ => trivial
            refine le_trans (le_of_eq (congrArg List.sum ?_))
              (hLossRec.2.2.2.2.1 i j s n x0 m0 hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
            apply List.map_congr_left
            intro k hk
            have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
            rw [getElem?_append_lt hklt, take_append_le tr suf (by omega)]
          · rcases hout with ⟨y, _, hout_y, hlt_y⟩
            have hout_y := hout_y _ hi'j (Nat.le_refl _)
            rw [htk_tr] at hout_y
            rw [htk_tr1] at hlt_y
            rw [hno_adv y hout_y] at hlt_y; cases hlt_y
        · rw [htk_tr, hrepairs_f] at hrep; cases hrep
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.1 s n)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hss hep hmin
        refine Nat.le_trans (Nat.le_of_eq (minRttWindowCount_append_noSend hilt ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin hlen7)
        intro w hw s0 n0 h0
        subst h0
        exact hmisc.1 s0 n0 hw
    -- LocalAddressOk
    · intro i j s ms hij hj
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j s ms hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_append_lt hilt] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_append_lt hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro x0 m0 hx
      rw [List.mem_append] at hx
      rcases hx with h | h
      · exact hRetRoute x0 m0 h
      · cases kind <;> simp only [suf, PreEstRxKind.suffix, List.mem_cons, List.not_mem_nil, or_false] at h
        · obtain ⟨rfl, -⟩ := Entry.received.inj h; simp [hrr]
        · rcases h with h | h
          · obtain ⟨rfl, -⟩ := Entry.received.inj h; simp [hrr]
          · cases h
        · obtain ⟨rfl, -⟩ := Entry.received.inj h; simp [hrr]
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact htriv_suf hSendData (fun _ => trivial) (fun _ => trivial)
    · exact htriv_suf hSendAfter (fun _ => trivial) (fun _ => trivial)
    · exact htriv_suf hFinAfter (fun _ => trivial) (fun _ => trivial)
    · apply forall_prefixes_append hAbortCall
      intro pe hpe hab
      cases kind with
      | stayLive | toListen =>
        simp only [suf, PreEstRxKind.suffix, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        subst hpe; rw [List.append_nil, hnab] at hab; cases hab
      | resetClose =>
        simp only [suf, PreEstRxKind.suffix, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl
        · rw [List.append_nil, hnab] at hab; cases hab
        · trivial
    · exact htriv_suf hRecvData (fun _ => trivial) (fun _ => trivial)
    -- AbortCloseOk
    · intro i ti hi
      exfalso
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2.2.2 ti .abort)
      rw [getElem?_append_lt hilt] at hi
      have hne_tr : ended (proj tr) = false :=
        (hvalid'.2.2.2.2.2.2.2.2.2.2 (proj tr, .received x)
          (by rw [withPrefix_snoc, List.mem_append, List.mem_singleton]; exact Or.inr rfl)).2.1
      have hmem_cl : Event.closed ti .abort ∈ proj tr :=
        List.mem_filterMap.mpr ⟨.wire (.closed ti .abort), List.mem_of_getElem? hi, rfl⟩
      have hend_of_closed : ∀ (p : List Event), Event.closed ti .abort ∈ p → ended p = true := by
        intro p hm
        induction p using List.reverseRecOn with
        | nil => cases hm
        | append_singleton init e ih =>
          unfold ended; rw [withPrefix_snoc, List.any_append]
          rw [List.mem_append, List.mem_singleton] at hm
          rcases hm with h | rfl
          · have := ih h; unfold ended at this; simp [this]
          · simp
      rw [hend_of_closed (proj tr) hmem_cl] at hne_tr; cases hne_tr
    -- RefusedOk
    · exact htriv_suf hRefused (fun _ => trivial) (fun _ => trivial)
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2.2.2 ti .userClose)
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 ti .close)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
    -- LossDetectedOk
    · exact htriv_suf hLossDet (fun _ => trivial) (fun _ => trivial)
    -- SynRequiresOpenOk
    · apply forall_prefixes_append hSynReq
      intro pe hpe
      cases kind with
      | stayLive | toListen =>
        simp only [suf, PreEstRxKind.suffix, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        subst hpe; dsimp only; rw [List.append_nil]
        exact hsyn_req
      | resetClose =>
        simp only [suf, PreEstRxKind.suffix, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl
        · dsimp only; rw [List.append_nil]; exact hsyn_req
        · trivial
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hexp
        have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt],
            fun j hij hjk s ms => by rw [getElem?_append_lt (by omega)]; exact hns j hij hjk s ms⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2.2.2 ti .timeout)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [getElem?_append_lt hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_append_le tr suf (by omega)])
        · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append_lt (by omega)],
            by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [inResponse_append_le tr suf (by omega)]⟩
    -- ReportSoundOk
    · intro i ti r hi
      by_cases hilt : i < tr.length
      · rw [getElem?_append_lt hilt] at hi
        have hrs := hRepSound i ti r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tc, cl, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], hfin⟩
        | aborted =>
          rcases hrs with ⟨j, x0, m0, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
            ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x0, m0, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], hact⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩)
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩)))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩)))
        | refused =>
          obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], hact,
            by rwa [take_append_le tr suf (by omega)]⟩
        | closing =>
          obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tu, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)],
            by rwa [take_append_le tr suf (by omega)]⟩
        | urgent n =>
          obtain ⟨j, x0, m0, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
          exact ⟨j, x0, m0, hji, by rwa [hre_eq j (by omega)],
            by rwa [getElem?_append_lt (by omega)], hact,
            by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)],
            uOff, by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)],
            by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, t0, ie', hir, hj, h1, h2, h3, h4, h5⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, t0, ie', by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], h1, h2, h3, h4,
            by rwa [take_append_le tr suf (by omega)]⟩
        | excessiveRetransmission =>
          rw [take_append_le tr suf (by omega)]; exact hrs
        | userTimeout =>
          rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, te, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
        | abandoned n =>
          rcases hrs with ⟨j, x, m, hir, hj, hact, hposq, hleq⟩ |
              ⟨j, tc, c, hir, hj, hc, hposq, hleq⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x, m, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], hact,
              by rwa [take_append_le tr suf (by omega)],
              by rwa [take_append_le tr suf (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, c, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], hc,
              by rwa [take_append_le tr suf (by omega)],
              by rwa [take_append_le tr suf (by omega)]⟩
      · rw [List.getElem?_append_right (by omega)] at hi
        cases kind with
        | stayLive | toListen =>
          have hm := List.mem_of_getElem? hi; simp [suf, PreEstRxKind.suffix] at hm
        | resetClose =>
          have hidx : i = tr.length + 1 := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, PreEstRxKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · rw [h0] at hi; simp [suf, PreEstRxKind.suffix] at hi
            · omega
          subst hidx
          rw [show tr.length + 1 - tr.length = 1 by omega] at hi
          simp only [suf, PreEstRxKind.suffix, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          by_cases hph : phase a (proj tr) = .synReceived
          · simp only [resetReport, hph, ↓reduceIte]
            exact ⟨tr.length, x, m, inResponse_next _ tr.length,
              by simp [tr', suf, PreEstRxKind.suffix, List.getElem?_append_right], hact_kind.1 rfl,
              by simp only [tr', List.take_left]; exact hph⟩
          · simp only [resetReport, hph, ↓reduceIte]
            exact Or.inl ⟨tr.length, x, m, inResponse_next _ tr.length,
              by simp [tr', suf, PreEstRxKind.suffix, List.getElem?_append_right], hact_kind.1 rfl⟩
    · have receivedOffer : TimestampOfferOkWith staleOffer a (tr ++ [.received x m]) reopened :=
        timestampOfferOkWith_snoc (fun _ _ h => nomatch h)
          (fun _ _ eq h => by
            injection eq with rxEq _
            subst rxEq
            rcases h with htw | ⟨hph, hinit, hrst⟩
            · rw [hntw] at htw; cases htw
            · simpa [isTwSynDrop, hntw] using hts_start hph hinit hrst) hTsOffer
      have receivedThrottle : ChallengeThrottleOk (cfgOf secret) cfg a (tr ++ [.received x m]) :=
        hThrottle.snoc (fun _ _ found => by cases found; exact hchallenge)
      have receivedIsn := hIsn.1.snoc_nonSend (e := Entry.received x m) (fun _ _ h => nomatch h)
      have receivedOrphan := hIsn.2.snoc (e := Entry.received x m) (fun _ same => nomatch same)
      cases kind with
      | stayLive | toListen => exact ⟨receivedOffer, receivedThrottle, receivedIsn, receivedOrphan⟩
      | resetClose =>
        simp only [PreEstRxKind.suffix]
        rw [show tr ++ [.received x m, .report x.t (resetReport a (proj tr))] =
          (tr ++ [.received x m]) ++ [.report x.t (resetReport a (proj tr))] by
            rw [List.append_assoc]; rfl]
        exact ⟨timestampOfferOkWith_snoc (fun _ _ h => nomatch h)
            (fun _ _ h => nomatch h) receivedOffer,
          receivedThrottle.snoc_nonReceive (fun _ _ h => nomatch h),
          receivedIsn.snoc_nonSend (fun _ _ h => nomatch h),
          receivedOrphan.snoc (fun _ same => nomatch same)⟩
  -- NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. reset recv
    · intro i x0 m0 hi hact
      rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
      · rw [getElem?_append_lt hilt] at hi
        have := hNoReset i x0 m0 hi hact
        simp only [tr', List.length_append]; omega
      · cases kind with
        | resetClose => simp [tr', suf, PreEstRxKind.suffix]
        | stayLive | toListen => exact absurd hact (hact_kind.2 (by intro h; cases h))
    -- 2. closed finished/timeWaitDone
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2.2.2 ti cl)
      rw [getElem?_append_lt hilt] at hi
      have := hNoClosed i ti cl hi hfin
      simp only [tr', List.length_append]; omega
    -- 3. urgent
    · intro i x0 m0 hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
      · rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hest hfin huo hcu hup ⊢
        obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x0 m0 hi hact hest hfin uOff huo hcu hup
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, n, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hn⟩
      · rw [htk_tr] at hest
        have hb := phase_synchronized_beq_of_no_fin (a := a) (tr := proj tr ++ [.received x0])
          (by simpa [ourFinSeq, txs, List.filterMap_append, Event.tx?] using hnfin)
        rw [hest, hnest'] at hb; exact absurd hb (by decide)
    -- 4. icmp
    · intro i ti ie' hi hsoft hinf hron
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.1 ti ie')
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hinf hron
      have := hNoIcmp i ti ie' hi hsoft hinf hron
      simp only [tr', List.length_append]; omega
    -- 5. user close
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 ti .close)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [tr', List.length_append]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    -- 6. R2 timerExpired
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      simp only [tr', List.length_append]; omega
    -- 7. lossDetected 1
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hle⟩
    -- 8. repairs
    · intro i x0 m0 hi hrep
      rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
      · rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x0 m0 hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hle⟩
      · rw [htk_tr, hrepairs_f] at hrep; cases hrep
    -- 9. lossDetected 2
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hpc, h1, h2, h3, h4⟩
    -- 10. RTT per RTT
    · intro i j s n x0 m0 hij hi hj hck hss honce hout hsampling
      rcases hrx_idx j x0 m0 hj with hjlt | ⟨rfl, rfl, rfl⟩
      · have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hss
        rw [take_append_le tr suf (by omega)] at honce
        rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hout
        have hsamp := (rttSamplingPossible_append a tr suf i j hjlt).mp hsampling
        obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x0 m0 hij hi hj hck hss honce hout hsamp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, hik, by rwa [hre_eq j hjlt], tk, r, by rwa [getElem?_append_lt hklt]⟩
      · rcases hout with ⟨y, _, hout_y, hlt_y⟩
        rw [htk_tr] at hout_y
        rw [htk_tr1] at hlt_y
        rw [hno_adv y hout_y] at hlt_y; cases hlt_y
    -- 11. userTimeout timerExpired
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hexp
      have := hNoUtExp i ti hi hexp
      simp only [tr', List.length_append]; omega
    -- 12. userTimeout closed
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2.2.2 ti .timeout)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_append_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_append_le tr suf (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append_lt (by omega)],
          by rwa [inResponse_append_le tr suf (by omega)],
          by rwa [inResponse_append_le tr suf (by omega)]⟩

end TcpLayerTopHandshakePreEstRxTrace
