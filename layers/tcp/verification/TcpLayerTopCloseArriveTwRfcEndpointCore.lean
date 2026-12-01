import TcpLayerTopCloseArriveReopenRfc
import TcpLayerAckStay
import TcpProtoSpec.Progress
import TcpLayerTopCloseArriveTwRfcValidTrace

/-! # TcpLayerTopCloseArriveTwRfc: the shared helpers and the core of EndpointTraceUntimed on tr ++ [.received x m] -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopCloseUserRfc TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveReopenRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwRfc

/-! ### Shared private helpers for `EndpointTraceUntimed` on `tr ++ [.received x m]` -/

theorem forall_prefixes_snoc_tw {M : Type} {P : List (Entry M) × Entry M → Prop}
    {tr : List (Entry M)} {e : Entry M}
    (h1 : ∀ pe ∈ prefixes tr, P pe) (h2 : P (tr, e)) :
    ∀ pe ∈ prefixes (tr ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc_tw, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact h1 pe h
  · exact h2

theorem lt_of_getElem?_snoc_ne_tw {α : Type} {l : List α} {x y : α} {k : Nat}
    (h : (l ++ [x])[k]? = some y) (hne : y ≠ x) : k < l.length :=
  (TcpLayerTopDataRfc.lt_length_of_getElem?_snoc_ne h hne.symm).1

theorem getElem?_snoc_lt_tw {α : Type} {l : List α} {x : α} {k : Nat}
    (hk : k < l.length) : (l ++ [x])[k]? = l[k]? :=
  List.getElem?_append_left hk

theorem take_snoc_le_tw {α : Type} (l : List α) (x : α) {k : Nat}
    (hk : k ≤ l.length) : (l ++ [x]).take k = l.take k :=
  List.take_append_of_le_length hk

theorem inResponse_snoc_le_tw {M : Type} (tr : List (Entry M)) (e : Entry M)
    {i k : Nat} (hk : k ≤ tr.length) :
    inResponse (tr ++ [e]) i k = inResponse tr i k :=
  TcpLayerTopDataRfc.inResponse_snoc_of_le tr e i k hk

theorem reactionEnd_snoc_nonReaction_tw {M : Type} (tr : List (Entry M)) (e : Entry M)
    (hnr : e.isReaction = false) {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [e]) j = reactionEnd tr j :=
  TcpLayerTopDataRfc.reactionEnd_snoc_nonReaction tr e j hj hnr

theorem maxSmssInRange_snoc_lt_tw {M : Type} (tr : List (Entry M)) (e : Entry M)
    {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [e]) lo hi = maxSmssInRange tr lo hi :=
  TcpLayerTopDataRfc.maxSmssInRange_snoc_of_lt tr e lo hi hhi

theorem range_filter_snoc_tw {n : Nat} {p : Nat → Bool} (hpn : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]; simp [hpn]

private theorem rtoAtReaction_snoc_nonReaction_tw {M : Type} (rto : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M) (hnr : e.isReaction = false) {j : Nat} (hj : j < tr.length) :
    rtoAtReaction rto a (tr ++ [e]) j = rtoAtReaction rto a tr j := by
  unfold rtoAtReaction
  rw [reactionEnd_snoc_nonReaction_tw tr e hnr hj]
  have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr j hj
  rw [take_snoc_le_tw tr e hre_le]

theorem lt_of_inResponse_tw {M : Type} {tr : List (Entry M)} {j i : Nat}
    (hir : inResponse tr j i = true) : j < i := by
  unfold inResponse at hir
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hir
  exact hir.1

theorem no_closed_of_not_ended_tw {M : Type} {tr : List (Entry M)}
    (hne : ended (proj tr) = false) :
    ∀ (k : Nat) t c, tr[k]? ≠ some (Entry.wire (.closed t c)) := by
  intro k t c hk
  have hmem_tr : (Entry.wire (.closed t c) : Entry M) ∈ tr := List.mem_of_getElem? hk
  have hmem_p : Event.closed t c ∈ proj tr :=
    List.mem_filterMap.mpr ⟨.wire (.closed t c), hmem_tr, rfl⟩
  have haux : ∀ acc xs (ev : Event), ev ∈ xs → ∃ pre, (pre, ev) ∈ withPrefixAux acc xs := by
    intro acc xs ev; induction xs generalizing acc with
    | nil => intro h; cases h
    | cons u v ih =>
      intro h; simp only [List.mem_cons] at h
      rcases h with rfl | hr
      · exact ⟨acc, List.mem_cons_self ..⟩
      · obtain ⟨pre, hpre⟩ := ih (acc ++ [u]) hr
        exact ⟨pre, List.mem_cons_of_mem _ hpre⟩
  obtain ⟨pre, hpre⟩ := haux [] (proj tr) (.closed t c) hmem_p
  unfold ended at hne
  have h1 := List.any_eq_false.mp hne (pre, .closed t c) hpre
  simp at h1

private theorem entry_not_sent_of_received {M : Type} (x : Rx) (m : RecvMore) (s : Tx) (ms : SendMore) :
    (Entry.received x m : Entry M) ≠ .sent s ms := fun h => by cases h

theorem entry_not_user_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (c : UserCall) :
    (Entry.received x m : Entry M) ≠ .user t c := fun h => by cases h

private theorem entry_not_rep_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (r : Report) :
    (Entry.received x m : Entry M) ≠ .report t r := fun h => by cases h

private theorem entry_not_rtt_of_received {M : Type} (x : Rx) (m : RecvMore) (t r : Nat) :
    (Entry.received x m : Entry M) ≠ .rtt t r := fun h => by cases h

theorem entry_not_tim_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) :
    (Entry.received x m : Entry M) ≠ .timerExpired t := fun h => by cases h

theorem entry_not_icmp_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (ic : IcmpError M) :
    (Entry.received x m : Entry M) ≠ .icmp t ic := fun h => by cases h

theorem entry_not_loss_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (y : UInt32) :
    (Entry.received x m : Entry M) ≠ .lossDetected t y := fun h => by cases h

private theorem entry_not_cong_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (c : CongestionVars) :
    (Entry.received x m : Entry M) ≠ .congestion t c := fun h => by cases h

theorem entry_not_wire_of_received {M : Type} (x : Rx) (m : RecvMore) (ev : Event) :
    (Entry.received x m : Entry M) ≠ .wire ev := fun h => by cases h

/-- Core `EndpointTraceUntimed` preservation for appending `.received x m` onto a
live `TIME-WAIT` endpoint trace (`timeWait = true`, `una = nxt`, `finDone = true`).
Works for both stay (`dropSilent`/`replyAck`/`process`) and `reset`! -/
theorem endpoint_snoc_tw_core {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
    (x : Rx) (m : RecvMore)
    (het : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (hports : ∀ y ∈ (proj tr).filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (ht : ∀ ev ∈ tr, ev.time ≤ x.t)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hnpab : pendingAbort a (proj tr) = false)
    (htw : timeWait a (proj tr) = true)
    (hph_sync : phase a (proj tr) = .synchronized)
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (htw_lt : x.t < twAnchor a (proj tr) + 2 * mslMs)
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hCap' : ∀ cap, (cfgOf secret).maxSndWndCap = some cap → (sndState a (proj tr ++ [.received x])).maxWnd ≤ cap)
    (hAg' : AgreedOk net.version (cfgOf secret).rcvShiftWanted (proj tr ++ [.received x]) a)
    (hrecv : RecvOk net (cfgOf secret) a (proj tr) x)
    (hnabort : tr.any Entry.abortCall = false)
    (hm_loc : m.localAddress = net.localAddress)
    (hm_rr : x.arrival.returnRoute = none)
    (offer : x.d.timestampOffer = tsOfferSetting a tr reopened)
    (challenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened := by
  have htw0 := htw
  unfold timeWait at htw0
  simp only [Bool.and_eq_true] at htw0
  obtain ⟨⟨hac, hofa⟩, hpf_some⟩ := htw0
  have hnla : lastAck a (proj tr) = false := by unfold lastAck; simp [hac]
  have hpf_not_none : (peerFinSeq a (proj tr)).isNone = false := by
    cases h : peerFinSeq a (proj tr) with
    | none => rw [h] at hpf_some; cases hpf_some
    | some _ => rfl
  have hnsyn_i : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process :=
    hnsyn.imp (fun h => by unfold Segment.isSyn at h; unfold Segment.isInitialSyn; simp [h]) id
  have hproj : proj (tr ++ [.received x m]) = proj tr ++ [.received x] := by
    simp [proj, List.filterMap_append, Entry.event?]
  have htr_p : ∀ ev ∈ proj tr, ev.time ≤ x.t := by
    intro ev hev
    obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp hev
    have hle := ht en hen
    cases en with
    | sent s _ => simp [Entry.event?] at hpr; subst hpr; exact hle
    | received r _ => simp [Entry.event?] at hpr; subst hpr; exact hle
    | wire w => simp [Entry.event?] at hpr; subst hpr; exact hle
    | user _ uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; exact hle
    | _ => simp [Entry.event?] at hpr
  rcases het with
    ⟨hShape, hTimes, hCfgV, hTsEq, hValid,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimCl, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, hIcmp, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2, hNoLoss1,
    hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtCl⟩
  set e : Entry M := .received x m
  set tr' := tr ++ [e]
  have hnr : e.isReaction = false := rfl
  have hne_rtt : ∀ t r, e ≠ Entry.rtt t r := fun _ _ h => by dsimp only [e] at h; cases h
  have hno_closed_in_tr := no_closed_of_not_ended_tw hne
  have hnot_last_recv_eq : ∀ i xr mr, tr'[i]? = some (.received xr mr) → i = tr.length → xr = x ∧ mr = m := by
    intro i xr mr hi hieq; subst hieq
    simp only [tr', e, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq, Entry.received.injEq] at hi
    exact ⟨hi.1.symm, hi.2.symm⟩
  have hnot_out_end : ∀ (s : Tx) (n : SendMore) (xr : Rx) (mr : RecvMore) (i : Nat),
      tr'[tr.length]? = some (.received xr mr) →
      (∃ y, occupies s.seg y = true ∧
        outstanding (sndState a (proj (tr'.take tr.length))) y = true ∧
        lt32 y (sndState a (proj (tr'.take (tr.length + 1)))).una = true) → False := by
    intro s n xr mr i _ ⟨y, _, hout, _⟩
    rw [take_snoc_le_tw tr e (le_refl _), List.take_length] at hout
    unfold outstanding inRange32 at hout
    rw [huna_nxt, UInt32.sub_self, UInt32.toNat_zero] at hout
    cases h : SerialArithmetic.distance SerialArithmetic.tcpBits (sndState a (proj tr)).nxt.toNat y.toNat <;>
      simp [h] at hout
  refine ⟨?_, ?_, hCfgV, hTsEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ShapeOk
    intro ev hev; rw [List.mem_append, List.mem_singleton] at hev
    rcases hev with h | rfl
    · exact hShape ev h
    · trivial
  · -- EntryTimesOk
    intro i j hij u v hu hv
    have hjlt : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hv).1; simpa [tr'] using this
    by_cases hjeq : j = tr.length
    · subst hjeq
      have hv' : v = e := Option.some.inj (by simpa [tr'] using hv.symm)
      subst hv'
      rw [getElem?_snoc_lt_tw (by omega)] at hu
      exact ht u (List.mem_of_getElem? hu)
    · rw [getElem?_snoc_lt_tw (by omega)] at hu hv
      exact hTimes i j hij u v hu hv
  · -- ValidTraceUntimed
    rw [hproj]
    exact validTraceUntimed_snoc_tw cfgOf secret net tolPpm a (proj tr) x hValid hports htr_p
      hne hnrst hnpab hnla htw_lt hCap' hAg' hrecv
  · -- RttClearOk
    exact forall_prefixes_snoc_tw hRttClear trivial
  · -- RetransmitTimingOk
    exact forall_prefixes_snoc_tw hRetxTim trivial
  · -- TimeoutResendOk
    intro i j t0 hij hi hne0
    dsimp only
    intro s ms hj hsack hmid hlt hdata hretx z hz
    have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s ms).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
    rw [take_snoc_le_tw tr e (by omega)] at hne0 hsack
    rw [take_snoc_le_tw tr e (by omega), take_snoc_le_tw tr e (by omega)] at hlt
    rw [take_snoc_le_tw tr e (by omega)] at hretx hz
    have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
      hmid k hik hkj r m' (by rwa [getElem?_snoc_lt_tw (by omega)])
    obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
      hTimResend i j t0 hij hi hne0 s ms hj hsack hmid' hlt hdata hretx z hz
    exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)],
      by rwa [take_snoc_le_tw tr e (by omega)], hocc⟩
  · -- RttSamplesOk
    intro k tk r hk
    have hklt := lt_of_getElem?_snoc_ne_tw hk (hne_rtt tk r).symm
    rw [getElem?_snoc_lt_tw hklt] at hk
    obtain ⟨j, xr, mr, hjk, htrig, hnrtt, hacks, hsrc⟩ := hRttSamp k tk r hk
    refine ⟨j, xr, mr, hjk, by rwa [take_snoc_le_tw tr e (by omega)],
      by rwa [take_snoc_le_tw tr e (by omega)], by rwa [take_snoc_le_tw tr e (by omega)], ?_⟩
    rcases hsrc with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ |
      ⟨hts_on, hticks⟩
    · exact Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt_tw (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)], by rwa [take_snoc_le_tw tr e (by omega)], hr,
        by rwa [take_snoc_le_tw tr e (by omega)]⟩
    · exact Or.inr ⟨by rwa [take_snoc_le_tw tr e (by omega)], hticks⟩
  · -- RttPerRttOk
    intro i j s n xr mr hij _ hi hj hss hso hocc hsamp
    have hj_le : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
    by_cases hjeq : j = tr.length
    · subst hjeq; exact False.elim (hnot_out_end s n xr mr i hj hocc)
    · have hjlt : j < tr.length := by omega
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hss
      rw [take_snoc_le_tw tr e (by omega)] at hso
      rw [take_snoc_le_tw tr e (by omega), take_snoc_le_tw tr e (by omega)] at hocc
      have hsamp' := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsamp
      obtain ⟨k, hik, hkre, tk, rk, hk⟩ := hNoRtt i j s n xr mr hij hi hj hss hso hocc hsamp'
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hjlt], tk, rk,
        by rwa [getElem?_snoc_lt_tw hklt]⟩
  · exact r1Ok_snoc_nonSend cfg a tr e (entry_not_sent_of_received x m) hR1
  · -- R2Ok
    refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m z n).symm
      rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hss hout hr2 ⊢
      exact hR2.1 j z n hj hss y hocc hout r2 hr2
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_tim_of_received x m ti).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at heo hr2 hreach hpa
      have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
      rcases hk with hk | ⟨hph, hpo, hk⟩
      · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          Or.inl (by rwa [getElem?_snoc_lt_tw hklt])⟩
      · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          Or.inr ⟨by rwa [take_snoc_le_tw tr e (by omega)],
            by rwa [take_snoc_le_tw tr e (by omega)],
            by rwa [getElem?_snoc_lt_tw hklt]⟩⟩
  · -- TimeoutCloseOk
    intro i ti c' hc' hi
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.closed ti c')).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    exact False.elim (hno_closed_in_tr i ti c' hi)
  · -- KeepAliveOk
    exact forall_prefixes_snoc_tw hKeepAlive trivial
  · -- CongestionRecordsOk
    exact hCongRec.snoc_nonSend_nonRecord (entry_not_sent_of_received x m) (entry_not_cong_of_received x m)
      (fun _ _ h => by dsimp only [e] at h; cases h)
  · -- CaPerRttOk
    intro i j s n xr mr hij hi hj hss hout
    have hj_le : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
    by_cases hjeq : j = tr.length
    · subst hjeq; exact False.elim (hnot_out_end s n xr mr i hj 
        (by obtain ⟨y, h1, h2, h3⟩ := hout; exact ⟨y, h1, h2 _ hij (Nat.le_refl _), h3⟩))
    · have hjlt : j < tr.length := by omega
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hss
      rw [TcpLayerAckStay.ackStay_append hjlt] at hout
      have hre_eq := reactionEnd_snoc_nonReaction_tw tr e hnr hjlt
      have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr j hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := TcpLayerTopDataRfc.reactionEnd_gt tr j
        omega
      dsimp only
      rw [hre_eq, maxSmssInRange_snoc_lt_tw tr e hhi_lt]
      simp only [tr', List.length_append, List.length_singleton]
      rw [range_filter_snoc_tw (by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n xr mr hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr e (by omega)]
  · -- CwndBoundOk
    exact forall_prefixes_snoc_tw hCwndBnd trivial
  · -- EceTimerOk
    refine ⟨fun i xr mr hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
      fun i xr mr hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s n).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hmay hred hcv
      rw [take_snoc_le_tw tr e (by omega)] at hnew
      obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
        hEceTim.1 i xr mr hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)],
        by rwa [rtoAtReaction_snoc_nonReaction_tw cfg.rto a tr e hnr hilt]⟩
    · have hklt := ecnHoldExpiry_snoc_lt hk rfl
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hklt] at hk
      rw [take_snoc_le_tw tr e (by omega)] at hmay hred hcv
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (e'.ecnHoldExpiry? = none) :=
        fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt_tw (by omega)])
      rw [rtoAtReaction_snoc_nonReaction_tw cfg.rto a tr e hnr hilt]
      exact hEceTim.2 i xr mr hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
  · -- EcnResponseOk
    intro i xr mr pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
    have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s n).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
    rw [take_snoc_le_tw tr e (by omega)] at hest hmay hcv hred
    rw [take_snoc_le_tw tr e (by omega)] at hss
    obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
      hEcnResp i xr mr pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
    exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)],
      by rwa [take_snoc_le_tw tr e (by omega)], by rwa [take_snoc_le_tw tr e (by omega)]⟩
  · -- CwndReducedOk
    refine ⟨fun i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp => ?_,
      fun i ti hi hest hect hflight hprobe j s ms hij hj hnsyn hnd hnp => ?_,
      fun i xr mr pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
      fun i ti hi => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s ms).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hcv hrec hect
      rw [take_snoc_le_tw tr e (by omega)] at hnd hnp
      obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
    · have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s ms).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hest hect hflight hprobe
      rw [take_snoc_le_tw tr e (by omega)] at hnd hnp
      obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight hprobe j s ms hij hj hnsyn hnd hnp
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
    · have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s n).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hest hmay hect hcv hred
      rw [take_snoc_le_tw tr e (by omega)] at hnd hnp
      obtain ⟨k, tk, hik, hkj, hk⟩ :=
        hCwndRed.2.2.1 i xr mr pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.cwndReduced ti)).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
      refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt_tw (by omega)]; exact hmid k hjk hki tk, ?_⟩
      rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨xr, mr, hj, h1, h2, h3, h4⟩
      · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt_tw (by omega)],
          by rwa [take_snoc_le_tw tr e (by omega)], hlt, by rwa [take_snoc_le_tw tr e (by omega)]⟩
      · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt_tw (by omega)]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt_tw (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨xr, mr, by rwa [getElem?_snoc_lt_tw (by omega)], h1, h2,
          by rwa [take_snoc_le_tw tr e (by omega)], by rwa [take_snoc_le_tw tr e (by omega)]⟩))
  · -- CloseReportOk (notice `hi_lt : i + 1 < tr'.length` gives `i < tr.length`!)
    intro i hi_lt
    refine ⟨fun xr mr hi hact => ?_, fun ti cl hi hfin => ?_⟩
    · have hilt : i < tr.length := by simp [tr'] at hi_lt; omega
      rw [getElem?_snoc_lt_tw hilt] at hi
      have hi1 : i + 1 < tr.length := hNoReset i xr mr hi hact
      obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 xr mr hi hact
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr e (by omega)], by rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr e (by omega)]; exact hk⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.closed ti cl)).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      exact False.elim (hno_closed_in_tr i ti cl hi)
  · -- UrgentReportOk (vacuous at `i = tr.length` because `(peerFinSeq a (proj tr)).isNone = false`!)
    intro i xr mr hi _ hact
    dsimp only
    intro hest hfin uOff huo hcu hup
    have hi_le : i < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
    by_cases hieq : i = tr.length
    · subst hieq
      rw [take_snoc_le_tw tr e (le_refl _), List.take_length, hpf_not_none] at hfin
      cases hfin
    · have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i xr mr hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
        by rwa [getElem?_snoc_lt_tw hklt], hn⟩
  · -- SendUrgentOk
    exact forall_prefixes_snoc_tw hSendUrg trivial
  · -- WindowUpdateBackedOk
    intro i s ms hi
    dsimp only
    intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_sent_of_received x m s ms).symm
    have hjlt : j < tr.length := by omega
    rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
    rw [take_snoc_le_tw tr e (by omega)] at hba hwu hall ⊢
    rw [take_snoc_le_tw tr e (by omega)]
    have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
      fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt_tw (by omega)])
    exact hWinUpd i s ms hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
  · -- UserCallsStateOk
    exact forall_prefixes_snoc_tw hUserState trivial
  · -- OpenOk
    refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j s ms hij hj hsyn => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_user_of_received x m ti ci).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
      refine ⟨(fun l hl => ?_), (fun b r hci hb hval j s ms hij hj hsyn hmid => ?_), h3⟩
      · obtain ⟨hla, hs, hr⟩ := h1 l hl
        refine ⟨hla, fun s ms hmem => ?_, fun xr mr hmem => ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with h | h
          · exact hs s ms h
          · exact absurd h.symm (entry_not_sent_of_received x m s ms)
        · rw [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with h | h
          · exact hr xr mr h
          · obtain ⟨rfl, rfl⟩ := Entry.received.inj h
            rw [← hla]; exact hm_loc
      · have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s ms).symm
        rw [getElem?_snoc_lt_tw hjlt] at hj
        have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
            y.seg.header.flags.syn = false :=
          fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt_tw (by omega)])
        obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j s ms hij hj hsyn hmid'
        exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)],
          fun n hjn => haddr n (by rwa [getElem?_snoc_lt_tw hjlt] at hjn)⟩
    · have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s ms).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j s ms hij hj hsyn
      exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
  · -- PushOk
    intro hnf; exact forall_prefixes_snoc_tw (hPush hnf) trivial
  · -- IcmpOk
    obtain ⟨hIcmp, hPmtu⟩ := hIcmp
    refine ⟨?_, hPmtu.append_neutral [e]
      (fun i ts ic => by cases i <;> simp [e, entry_not_icmp_of_received x m])
      (fun i ts limit => by cases i <;> simp [e, entry_not_wire_of_received x m])⟩
    refine ⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_rep_of_received x m ti _).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      exact hIcmp.1 i ti ci hi
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_icmp_of_received x m ti ie).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
      · rw [take_snoc_le_tw tr e (by omega)] at hinf hron
        have hi1 : i + 1 < tr.length := hNoIcmp i ti ie hi hsoft hinf hron
        obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
        exact ⟨t', by rwa [getElem?_snoc_lt_tw hi1]⟩
      · refine ⟨fun s ms hk hrst => ?_, fun tk hk => ?_⟩
        · have hklt := lt_of_getElem?_snoc_ne_tw hk (entry_not_sent_of_received x m s ms).symm
          have hi1 : i + 1 < tr.length := by omega
          rw [getElem?_snoc_lt_tw hklt] at hk
          rw [take_snoc_le_tw tr e (by omega)]
          have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
            fun j hij hjk => by
              obtain ⟨t', r, hj⟩ := hrep j hij hjk
              exact ⟨t', r, by rwa [getElem?_snoc_lt_tw (by omega)] at hj⟩
          exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 s ms hk hrst
        · have hklt := lt_of_getElem?_snoc_ne_tw hk (entry_not_wire_of_received x m (.closed tk .abort)).symm
          rw [getElem?_snoc_lt_tw hklt] at hk
          exact False.elim (hno_closed_in_tr k tk .abort hk)
  · -- IpFieldsOk
    exact forall_prefixes_snoc_tw hIpFields trivial
  · -- LossRecoveryOk
    refine ⟨fun i ti y hi _ hep => ?_, _root_.TcpProtoSpec.recoveryRoundOk_snoc_nonSend hLossRec.2.1 (entry_not_sent_of_received x m),
      fun i xr mr hi hrep _ => ?_, fun i xr mr hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
      fun i j s n xr mr hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
      fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hr => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_loss_of_received x m ti y).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
        by rwa [getElem?_snoc_lt_tw hklt], hle⟩
    · have hi_le : i < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
      by_cases hieq : i = tr.length
      · obtain ⟨rfl, -⟩ := hnot_last_recv_eq i xr mr hi hieq
        rw [hieq, take_snoc_le_tw tr e (le_refl _), List.take_length,
          repairs_tw_false hiss huna_nxt hnsyn_i] at hrep
        cases hrep
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_tw hilt] at hi
        rw [take_snoc_le_tw tr e (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i xr mr hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
          by rwa [getElem?_snoc_lt_tw hklt], hle⟩
    · have hklt := lt_of_getElem?_snoc_ne_tw hk (entry_not_cong_of_received x m tk cv).symm
      have hi_le : i < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
      by_cases hieq : i = tr.length
      · obtain ⟨rfl, -⟩ := hnot_last_recv_eq i xr mr hi hieq
        rw [hieq, take_snoc_le_tw tr e (le_refl _), List.take_length,
          repairs_tw_false hiss huna_nxt hnsyn_i] at hrep
        cases hrep
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hklt] at hk
        rw [take_snoc_le_tw tr e (by omega)] at hrep
        rw [take_snoc_le_tw tr e (by omega)] at hcub hpc
        rw [reactionEnd_snoc_nonReaction_tw tr e hnr hilt] at hrek
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ j →
                 ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hbj e' hj
          have hm := hmid j hij hbj e' (by rwa [getElem?_snoc_lt_tw (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hre pc' hpc'
            exact hm (by rw [reactionEnd_snoc_nonReaction_tw tr e hnr hilt]; exact hre) pc'
              (by rwa [take_snoc_le_tw tr e (by omega)])
          | _ => exact hm
        exact hLossRec.2.2.2.1 i xr mr hi hrep k tk cv hrek hk hcub hmid' pc hpc
    · have hj_le : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq; exact False.elim (hnot_out_end s n x' m' i' hj 
        (by obtain ⟨y, h1, h2, h3⟩ := hout; exact ⟨y, h1, h2 _ hi'j (Nat.le_refl _), h3⟩))
      · have hjlt : j < tr.length := by omega
        have hi'lt : i' < tr.length := by omega
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hi'lt] at hi'
        rw [getElem?_snoc_lt_tw hjlt] at hj
        rw [take_snoc_le_tw tr e (by omega)] at hrep
        rw [take_snoc_le_tw tr e (by omega)] at hss
        rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
        have hre_eq := reactionEnd_snoc_nonReaction_tw tr e hnr hjlt
        have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr j hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := TcpLayerTopDataRfc.reactionEnd_gt tr j
          omega
        rw [hre_eq] at hmid ⊢
        rw [maxSmssInRange_snoc_lt_tw tr e hhi_lt]
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc_tw (by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hbk e' hk
          have hm := hmid k hik hbk e' (by rwa [getElem?_snoc_lt_tw (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hre pc' hpc'
            exact hm (by rw [reactionEnd_snoc_nonReaction_tw tr e hnr hilt]; exact hre) pc'
              (by rwa [take_snoc_le_tw tr e (by omega)])
          | _ => exact hm
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n xr mr hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr e (by omega)]
    · dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_loss_of_received x m ti y).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
        by rwa [getElem?_snoc_lt_tw hklt], hpc, h1, h2, h3, h4⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_sent_of_received x m s n).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hss hep hr
      simp only [tr', List.length_append, List.length_singleton]
      rw [range_filter_snoc_tw (by simp [e])]
      refine le_trans (le_of_eq (congrArg List.length ?_))
        (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hr)
      apply List.filter_congr; intro k hk
      have hklt : k < tr.length := List.mem_range.mp hk
      rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr e (by omega)]
  · -- LocalAddressOk
    intro i j s ms hij hj
    have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s ms).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt_tw hjlt] at hj
    obtain ⟨h1, h2⟩ := hLocAddr i j s ms hij hj
    exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt_tw hilt] at hi),
      fun y n hi => h2 y n (by rwa [getElem?_snoc_lt_tw hilt] at hi)⟩
  · -- ReturnRouteFromOptionOk
    intro xr mr hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | h
    · exact hRetRoute xr mr h
    · obtain ⟨rfl, rfl⟩ := Entry.received.inj h
      intro hsome; rw [hm_rr] at hsome; cases hsome
  · -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    exact forall_prefixes_snoc_tw hSendData trivial
  · exact forall_prefixes_snoc_tw hSendAfter trivial
  · exact forall_prefixes_snoc_tw hFinAfter trivial
  · exact forall_prefixes_snoc_tw hAbortCall (fun h => by rw [hnabort] at h; cases h)
  · exact forall_prefixes_snoc_tw hRecvData trivial
  · -- AbortCloseOk
    intro i ti hi
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.closed ti .abort)).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    exact False.elim (hno_closed_in_tr i ti .abort hi)
  · -- RefusedOk
    exact forall_prefixes_snoc_tw hRefused trivial
  · -- CloseCallOk
    refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.closed ti .userClose)).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      exact False.elim (hno_closed_in_tr i ti .userClose hi)
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_user_of_received x m ti .close).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hlv hph ⊢
      obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
      refine ⟨fun _ => ?_, fun hq _ => ?_⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr e (by omega)], by rwa [getElem?_snoc_lt_tw hklt]⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr e (by omega)], by rwa [getElem?_snoc_lt_tw hklt]⟩
  · -- LossDetectedOk, SynRequiresOpenOk
    exact forall_prefixes_snoc_tw hLossDet trivial
  · apply forall_prefixes_snoc_tw hSynReq
    change (_ → _ → _) ∧ (_ → x.seg.isSyn = true → x.d.action = .process → _)
    refine ⟨fun hph0 _ => ?_, fun _ hsyn hprocess => ?_⟩
    · rw [hph_sync] at hph0
      cases hph0
    · exact False.elim (hnsyn.elim (fun hn => by rw [hn] at hsyn; cases hsyn)
        (fun hn => hn hprocess))
  · -- UserTimeoutOk
    refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_tim_of_received x m ti).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hexp
      have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr e (by omega)], by rwa [getElem?_snoc_lt_tw hklt],
          fun j hij hjk s ms => by rw [getElem?_snoc_lt_tw (by omega)]; exact hns j hij hjk s ms⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr e (by omega)], by rwa [getElem?_snoc_lt_tw hklt]⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.closed ti .timeout)).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      exact False.elim (hno_closed_in_tr i ti .timeout hi)
  · -- ReportSoundOk
    refine ⟨?_, ?_, ?_, ?_⟩
    rotate_left
    · exact timestampOfferOk_snoc (fun s n eq => (entry_not_sent_of_received x m s n eq).elim)
        (fun _ _ eq _ => by dsimp only [e] at eq; cases eq; exact offer) hTsOffer
    · exact hChallenge.snoc (fun _ _ eq => by dsimp only [e] at eq; cases eq; exact challenge)
    · exact hIsn.snoc_nonSend (entry_not_sent_of_received x m)
    intro i ti r hi
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_rep_of_received x m ti r).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    have hrs := hRepSound i ti r hi
    cases r with
    | closedNormally =>
      obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
      have hji := lt_of_inResponse_tw hir
      exact ⟨j, tc, cl, by rwa [inResponse_snoc_le_tw tr e (by omega)],
        by rwa [getElem?_snoc_lt_tw (by omega)], hfin⟩
    | aborted =>
      rcases hrs with ⟨j, xr, mr, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
        ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
      · have hji := lt_of_inResponse_tw hir
        exact Or.inl ⟨j, xr, mr, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          by rwa [getElem?_snoc_lt_tw (by omega)], hact⟩
      · have hji := lt_of_inResponse_tw hir
        exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          by rwa [getElem?_snoc_lt_tw (by omega)]⟩)
      · have hji := lt_of_inResponse_tw hir
        exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          by rwa [getElem?_snoc_lt_tw (by omega)]⟩))
      · have hji := lt_of_inResponse_tw hir
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          by rwa [getElem?_snoc_lt_tw (by omega)]⟩)))
      · have hji := lt_of_inResponse_tw hir
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          by rwa [getElem?_snoc_lt_tw (by omega)]⟩)))
    | refused =>
      obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
      have hji := lt_of_inResponse_tw hir
      exact ⟨j, x, m, by rwa [inResponse_snoc_le_tw tr e (by omega)],
        by rwa [getElem?_snoc_lt_tw (by omega)], hact,
        by rwa [take_snoc_le_tw tr e (by omega)]⟩
    | closing =>
      obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
      have hji := lt_of_inResponse_tw hir
      exact ⟨j, tu, by rwa [inResponse_snoc_le_tw tr e (by omega)],
        by rwa [getElem?_snoc_lt_tw (by omega)], by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)]⟩
    | icmp ipv6 typ code =>
      obtain ⟨j, ti', ie, hir, hj, h1, h2, h3, h4, hinf⟩ := hrs
      have hji := lt_of_inResponse_tw hir
      exact ⟨j, ti', ie, by rwa [inResponse_snoc_le_tw tr e (by omega)],
        by rwa [getElem?_snoc_lt_tw (by omega)], h1, h2, h3, h4,
        by rwa [take_snoc_le_tw tr e (by omega)]⟩
    | excessiveRetransmission =>
      obtain ⟨y, ho, hreach, hpa⟩ := hrs
      exact ⟨y, by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)]⟩
    | userTimeout =>
      rcases hrs with ⟨j, tc, hir, hj, hexp⟩ | ⟨j, te, hir, hj, hexp⟩
      · have hji := lt_of_inResponse_tw hir
        exact Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          by rwa [getElem?_snoc_lt_tw (by omega)],
          by rwa [take_snoc_le_tw tr e (by omega)]⟩
      · have hji := lt_of_inResponse_tw hir
        exact Or.inr ⟨j, te, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          by rwa [getElem?_snoc_lt_tw (by omega)],
          by rwa [take_snoc_le_tw tr e (by omega)]⟩
    | abandoned n =>
      obtain ⟨j, x, m, hir, hj, hact, hrstq, hposq, hleq⟩ := hrs
      have hji := lt_of_inResponse_tw hir
      exact ⟨j, x, m, by rwa [inResponse_snoc_le_tw tr e (by omega)],
        by rwa [getElem?_snoc_lt_tw (by omega)], hact, hrstq,
        by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)]⟩
    | urgent n =>
      obtain ⟨j, xr, mr, hji, hre, hj, hact, hest, hfin, uOff, huo, hlt, hup, hn⟩ := hrs
      exact ⟨j, xr, mr, hji, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr (by omega)],
        by rwa [getElem?_snoc_lt_tw (by omega)], hact,
        by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)], uOff,
        by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)]⟩

end TcpLayerTopCloseArriveTwRfc
