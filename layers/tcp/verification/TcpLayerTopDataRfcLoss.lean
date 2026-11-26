import TcpLayerTopDataRfcReactTrace

/-! # Frozen RFC trace and host-log snoc preservation for `.lossDetected` and `.wire (.cwndReduced)`

Completes the frozen RFC snoc library for ALL Phase 2 arrival reaction-burst entries:
* `endpointTraceUntimed_snoc_lossDetected`, `recReads_snoc_last_lossDetected`,
  `hostReads_snoc_conn_lossDetected`
* `validTraceUntimed_snoc_cwndReduced`, `endpointTraceUntimed_snoc_cwndReduced`,
  `recReads_snoc_last_cwndReduced`, `hostReads_snoc_conn_cwndReduced`
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcLoss

variable {Message : Type}

/-! ## Protocol invariance lemmas for `Event.cwndReduced t` -/

theorem proj_snoc_cwndReduced (tr : List (Entry Message)) (t : Nat) :
    proj (tr ++ [.wire (.cwndReduced t)]) = proj tr ++ [.cwndReduced t] := by
  rw [proj_append]; rfl

theorem txs_snoc_cwndReduced (p : List Event) (t : Nat) :
    txs (p ++ [.cwndReduced t]) = txs p := by
  rw [txs_append]; simp [txs, Event.tx?]

theorem rxs_snoc_cwndReduced (p : List Event) (t : Nat) :
    rxs (p ++ [.cwndReduced t]) = rxs p := by
  rw [rxs_append]; simp [rxs, Event.rx?]

theorem ourSyns_snoc_cwndReduced (p : List Event) (t : Nat) :
    ourSyns (p ++ [.cwndReduced t]) = ourSyns p := by
  unfold ourSyns; rw [txs_snoc_cwndReduced]

theorem bytesSent_snoc_cwndReduced (p : List Event) (t t0 : Nat) :
    bytesSent (p ++ [.cwndReduced t]) t0 = bytesSent p t0 := by
  unfold bytesSent; rw [txs_snoc_cwndReduced]

theorem ended_snoc_cwndReduced (p : List Event) (t : Nat) :
    ended (p ++ [.cwndReduced t]) = ended p := by
  unfold ended
  rw [withPrefix_snoc, List.any_append]
  simp

theorem sndState_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    sndState a (p ++ [.cwndReduced t]) = sndState a p := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem connectionPortsOk_snoc_cwndReduced (p : List Event) (t : Nat)
    (h : ConnectionPortsOk p) :
    ConnectionPortsOk (p ++ [.cwndReduced t]) := by
  unfold ConnectionPortsOk at h ⊢
  rw [List.filterMap_append]
  simpa using h

theorem acksSpent_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    acksSpent a (p ++ [.cwndReduced t]) = acksSpent a p := by
  unfold acksSpent
  rw [withPrefix_snoc, List.filter_append]
  simp

theorem ackCountOk_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat)
    (h : AckCountOk a p) :
    AckCountOk a (p ++ [.cwndReduced t]) := by
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · intro n
    by_cases hn : n ≤ p.length
    · rw [List.take_append_of_le_length hn]; exact h1 n
    · have hge : (p ++ [Event.cwndReduced t]).length ≤ n := by simp; omega
      rw [List.take_of_length_le hge, acksSpent_snoc_cwndReduced, rxs_snoc_cwndReduced]
      have hlen := h1 p.length
      rw [List.take_length] at hlen
      exact hlen
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with hpe | rfl
    · exact h2 pe hpe
    · trivial

theorem validTraceUntimed_snoc_cwndReduced {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {t : Nat}
    (h : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ t)
    (hev : EventOk net (cfgOf secret) a (p, .cwndReduced t)) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.cwndReduced t]) := by
  rcases h with ⟨hPorts, hm1, hm2, hCap, hp1, hp2, hTimes, hTsClk, hIsnClk, hAckCnt, hEvs⟩
  refine ⟨connectionPortsOk_snoc_cwndReduced p t hPorts, hm1, hm2, ?_, hp1, hp2,
    timesOk_snoc p (.cwndReduced t) hTimes htime, ?_, ?_,
    ackCountOk_snoc_cwndReduced a p t hAckCnt, ?_⟩
  · intro cap hcap
    rw [sndState_snoc_cwndReduced]; exact hCap cap hcap
  · rw [txs_snoc_cwndReduced]
    intro hts
    have := hTsClk hts
    have hfn : bytesSent (p ++ [.cwndReduced t]) = bytesSent p :=
      funext (bytesSent_snoc_cwndReduced p t)
    rw [hfn]; exact this
  · rw [ourSyns_snoc_cwndReduced]; exact hIsnClk
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with hpe | rfl
    · exact hEvs pe hpe
    · exact hev

/-! ## `EndpointTraceUntimed` snoc preservation for `.lossDetected t y` -/

private theorem ld_ne_sent (t : Nat) (y : UInt32) (s : Tx) (n : SendMore) :
    (Entry.lossDetected t y : Entry Message) ≠ .sent s n := by intro h; cases h
private theorem ld_ne_received (t : Nat) (y : UInt32) (x : Rx) (m : RecvMore) :
    (Entry.lossDetected t y : Entry Message) ≠ .received x m := by intro h; cases h
private theorem ld_ne_rtt (t : Nat) (y : UInt32) (t' r : Nat) :
    (Entry.lossDetected t y : Entry Message) ≠ .rtt t' r := by intro h; cases h
private theorem ld_ne_timer (t : Nat) (y : UInt32) (t' : Nat) :
    (Entry.lossDetected t y : Entry Message) ≠ .timerExpired t' := by intro h; cases h
private theorem ld_ne_wire (t : Nat) (y : UInt32) (ev : Event) :
    (Entry.lossDetected t y : Entry Message) ≠ .wire ev := by intro h; cases h
private theorem ld_ne_cong (t : Nat) (y : UInt32) (t' : Nat) (c : CongestionVars) :
    (Entry.lossDetected t y : Entry Message) ≠ .congestion t' c := by intro h; cases h
private theorem ld_ne_report (t : Nat) (y : UInt32) (t' : Nat) (r : Report) :
    (Entry.lossDetected t y : Entry Message) ≠ .report t' r := by intro h; cases h
private theorem ld_ne_icmp (t : Nat) (y : UInt32) (t' : Nat) (ic : IcmpError Message) :
    (Entry.lossDetected t y : Entry Message) ≠ .icmp t' ic := by intro h; cases h
private theorem ld_ne_user (t : Nat) (y : UInt32) (t' : Nat) (c : UserCall) :
    (Entry.lossDetected t y : Entry Message) ≠ .user t' c := by intro h; cases h
private theorem ld_ne_refused (t : Nat) (y : UInt32) (t' : Nat) (c : UserCall) (e : CallError) :
    (Entry.lossDetected t y : Entry Message) ≠ .refused t' c e := by intro h; cases h

/-- Appending `.lossDetected t y` to a valid endpoint trace with
`NoPendingEndpointObligations` preserves all 44 conjuncts of `EndpointTraceUntimed`
given `LossDetectedOk`'s single-step evidence `hloss_ok` and timestamp monotonicity. -/
theorem endpointTraceUntimed_snoc_lossDetected {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat} {y : UInt32}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (htime : ∀ x ∈ tr, x.time ≤ t)
    (hloss_ok :
      let st := sndState a (proj tr)
      outstanding st y = true ∧
      ((3 ≤ dupAcks a tr ∧ y = st.una) ∨
       sackIsLost a tr y = true ∨
       ((lossEpisode a tr).1.isSome = true ∧ y = st.una ∧
         match lastTrigger tr with
         | some (j, .received x _) => acksNew a (proj (tr.take j)) x = true
         | _ => false)) ∧
      ((lossEpisode a tr).1 = none → rtoRecoveryPoint a tr = none)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.lossDetected t y]) reopened := by
  let e : Entry Message := .lossDetected t y
  have hproj : proj (tr ++ [e]) = proj tr := proj_snoc_none tr e rfl
  have hnr : e.isReaction = false := rfl
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsNew, hValid,
     hRttClear, hRetrans, hTimeoutResend, hRttSamples, hRttPerRtt,
     hR1, hR2, hTimeoutClose, hKeepAlive,
     hCongRec, hCaPerRtt, hCwndBound, hEceTimer, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWndUpd,
     hUserState, hOpen, hPush, hIcmp, hIpFields, hLossRec, hLocalAddr, hRetRoute,
     hSendData, hSendAfterClose, hFinAfterClose, hAbortCall, hRecvData,
     hAbortClose, hRefused, hCloseCall, hLossDet, hSynReq, hUserTimeout, hRepSound, hTsOffer⟩
  rcases hnp with ⟨hnp1, hnp2, hnp3, hnp4, hnp5, hnp6, hnp7, hnp8, hnp9, hnp10, hnp11, hnp12⟩
  refine ⟨?_, ?_, hCfgV, hTsNew, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hShape x hx
    · simp only [List.mem_singleton] at hx; subst hx; trivial
  · intro i j hij x1 x2 hi hj
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hltj] at hj
      exact hTimes i j hij x1 x2 hi hj
    · by_cases heqj : j = tr.length
      · subst heqj; simp at hj; subst hj
        rw [getElem?_snoc_lt hij] at hi
        exact htime x1 (List.mem_of_getElem? hi)
      · have : (tr ++ [e]).length ≤ j := by simp; omega
        rw [List.getElem?_eq_none this] at hj; cases hj
  · rw [hproj]; exact hValid
  · unfold RttClearOk; rw [forall_snoc]; exact ⟨hRttClear, trivial⟩
  · unfold RetransmitTimingOk; rw [forall_snoc]; exact ⟨hRetrans, trivial⟩
  · intro i j t0 hij hi hout
    dsimp only
    intro x m hj hsack hmid hltuna hdata hret z hz
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_sent t y x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hout hsack hltuna
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hltuna hret hz
    have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = [] := by
      intro k hk1 hk2 r m' hk hact
      exact hmid k hk1 hk2 r m' (by rw [getElem?_snoc_lt (by omega)]; exact hk) hact
    obtain ⟨k, y0, n, hk1, hk2, hk, hss, hocc⟩ :=
      hTimeoutResend i j t0 hij hi hout x m hj' hsack hmid' hltuna hdata hret z hz
    exact ⟨k, y0, n, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
      by rw [take_snoc_of_le (by omega)]; exact hss, hocc⟩
  · intro k t0 r hk
    obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (ld_ne_rtt t y t0 r)
    obtain ⟨j, x, m, hjk, htrig, hno, hacks, hdisj⟩ := hRttSamples k t0 r hk'
    refine ⟨j, x, m, hjk, ?_, ?_, ?_, ?_⟩
    · rw [take_snoc_of_le (Nat.le_of_lt hltk)]; exact htrig
    · rw [take_snoc_of_le (Nat.le_of_lt hltk)]; exact hno
    · rw [take_snoc_of_le (by omega)]; exact hacks
    · rcases hdisj with ⟨i, s, n, hij, hi, hss, hocc, hdt, hok⟩ | ⟨hts, i, s, n, hij, hi, hdt, hech⟩
      · left
        refine ⟨i, s, n, hij, by rw [getElem?_snoc_lt (by omega)]; exact hi,
          by rw [take_snoc_of_le (by omega)]; exact hss,
          by rw [take_snoc_of_le (by omega)]; exact hocc,
          hdt, by rw [take_snoc_of_le (by omega)]; exact hok⟩
      · right
        exact ⟨by rw [take_snoc_of_le (by omega)]; exact hts,
          i, s, n, hij, by rw [getElem?_snoc_lt (by omega)]; exact hi, hdt, hech⟩
  · intro i j s n x m hij _ hi hj hss hso hocc hsampling
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_received t y x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso
    have hsamp := (rttSamplingPossible_append a tr [e] i j hltj).mp hsampling
    obtain ⟨k, hik, hkre, t', r, hk⟩ := hnp10 i j s n x m hij hi hj' hss hso hocc hsamp
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr e j hltj hnr]; exact hkre,
      t', r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  · intro i j x m z n y0 hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_sent t y z n)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss1
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss2 hreach hpa ⊢
    have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
        streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y0 = false := by
      intro k hk1 hk2 w o hk hssk
      exact hmid k hk1 hk2 w o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        (by rw [take_snoc_of_le (by omega)]; exact hssk)
    obtain ⟨⟨k1, t1, hk1a, hk1b, hk1⟩, hrep⟩ := hR1 i j x m z n y0 hij hi hj' hss1 hocc1 hss2 hocc2 hreach hpa hmid'
    refine ⟨⟨k1, t1, hk1a, hk1b, by rw [getElem?_snoc_lt (by omega)]; exact hk1⟩, fun hron => ?_⟩
    obtain ⟨k2, t2, hk2a, hk2b, hk2⟩ := hrep hron
    have hltk2 : k2 < tr.length := Nat.lt_trans hk2a.1 hltj
    have hss_snoc : sameStall a (tr ++ [Entry.lossDetected t y]) y0 k2 j := by
      obtain ⟨hk2j, h1, h2⟩ := hk2a
      refine ⟨hk2j, fun l hl1 hl2 => ?_, fun l r m' hl1 hl2 hl hack hact => ?_⟩
      · rw [take_snoc_of_le (by omega), take_snoc_of_le (Nat.le_of_lt hltj)]
        exact h1 l hl1 hl2
      · rw [getElem?_snoc_lt (by omega)] at hl
        rw [take_snoc_of_le (by omega), take_snoc_of_le (by omega)]
        exact h2 l r m' hl1 hl2 hl hack hact
    exact ⟨k2, t2, hss_snoc, by rw [take_snoc_of_le (Nat.le_of_lt hltk2)]; exact hk2b,
      by rw [getElem?_snoc_lt hltk2]; exact hk2⟩
  · refine ⟨?_, ?_⟩
    · intro j z n hj hss y0 hocc hout r2 hr2
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_sent t y z n)
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss hout hr2 ⊢
      exact hR2.1 j z n hj' hss y0 hocc hout r2 hr2
    · intro i t0 hi _ y0 hy r2 hr2 hreach hpa
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_timer t y t0)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hy hr2 hreach hpa
      have hi1 := hnp6 i t0 hi' y0 hy r2 hr2 hreach hpa
      obtain ⟨k, t', hresp, hk⟩ := hR2.2 i t0 hi' hi1 y0 hy r2 hr2 hreach hpa
      have hltk : k < tr.length := by
        rcases hk with hk | ⟨_, _, hk⟩ <;> exact (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp, ?_⟩
      rcases hk with hk | ⟨hp, hpo, hk⟩
      · exact Or.inl (by rw [getElem?_snoc_lt hltk]; exact hk)
      · exact Or.inr ⟨by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hp,
          by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hpo,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
  · intro i t0 cause hcause hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_wire t y _)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hTimeoutClose i t0 cause hcause hi' with ⟨j, te, y0, r2, hresp, hj, hrest⟩ | h2 | h3
    · have hji := lt_of_inResponse hresp
      exact Or.inl ⟨j, te, y0, r2,
        by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hrest⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · unfold KeepAliveOk; rw [forall_snoc]; exact ⟨hKeepAlive, trivial⟩
  · unfold CongestionRecordsOk; refine ⟨?_, ?_, ?_⟩
    · rw [forall_snoc]; exact ⟨hCongRec.1, trivial⟩
    · intro i t0 hi hest hcn hout j x m hij hj hss hdata
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_sent t y x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hcn hout ⊢
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
      obtain ⟨k, t', c, hk1, hk2, hk, hcw, hss2⟩ := hCongRec.2.1 i t0 hi hest hcn hout j x m hij hj' hss hdata
      exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hcw, hss2⟩
    · intro i x m hi hacks hrec hep pc hpc j s n hij hj hss hdata
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_sent t y s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hacks hrec hep hpc
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
      obtain ⟨k, t', c, hk1, hk2, hk, hcw⟩ := hCongRec.2.2 i x m hi hacks hrec hep pc hpc j s n hij hj' hss hdata
      exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hcw⟩
  · intro i j s n x m hij hi hj hss hocc
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_received t y x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    have hre_eq := reactionEnd_snoc_nonReaction tr e j hltj hnr
    have hre_le := reactionEnd_le_length tr j hltj
    have hre_pos : 0 < reactionEnd tr j := Nat.lt_of_le_of_lt (Nat.zero_le _) (reactionEnd_gt tr j)
    have hhi_lt : reactionEnd tr j - 1 < tr.length := by omega
    dsimp only
    rw [hre_eq, maxSmssInRange_snoc_of_lt tr e i (reactionEnd tr j - 1) hhi_lt,
      List.length_append, List.length_singleton]
    have hflt : (List.range (tr.length + 1)).filter (fun k => decide (i < k ∧ k ≤ reactionEnd tr j - 1)) =
        (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ reactionEnd tr j - 1)) :=
      range_filter_snoc_lt tr.length _ (reactionEnd tr j - 1) hhi_lt (fun k hk => (of_decide_eq_true hk).2)
    rw [hflt]
    refine Nat.le_trans (Nat.le_of_eq ?_) (hCaPerRtt i j s n x m hij hi hj' hss hocc)
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [List.mem_filter] at hk
    have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
    rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
  · unfold CwndBoundOk; rw [forall_snoc]; exact ⟨hCwndBound, trivial⟩
  · refine ⟨?_, ?_⟩
    · intro i x m hi hact hece hecn hred c hcn hcw j s n hij hj hnew
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_sent t y s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew
      obtain ⟨k, t', hk1, hk2, hk, hdt⟩ := hEceTimer.1 i x m hi hact hece hecn hred c hcn hcw j s n hij hj' hnew
      have hre_le := reactionEnd_le_length tr i hlti
      refine ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, ?_⟩
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_nonReaction tr e i hlti hnr, take_snoc_of_le hre_le]
      exact hdt
    · intro i x m hi hact hece hecn hred c hcn hcw k t0 hik hk hno
      obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (ld_ne_timer t y t0)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      have hno' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True) := by
        intro j hj1 hj2 e' hj
        exact hno j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
      have hdt := hEceTimer.2 i x m hi hact hece hecn hred c hcn hcw k t0 hik hk' hno'
      have hre_le := reactionEnd_le_length tr i hlti
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_nonReaction tr e i hlti hnr, take_snoc_of_le hre_le]
      exact hdt
  · intro i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hdata
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_sent t y s n)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hcn hred ⊢
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
    obtain ⟨k, t', c, hk1, hk2, hk, hss2, hcw2⟩ :=
      hEcnResp i x m pc hi hact hece hest hecn hcn hred j s n hij hj' hss hdata
    exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hss2, hcw2⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t0 c pc hi hcn hltcw hndef hect j x m hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_sent t y x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcn hndef hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.1 i t0 c pc hi hcn hltcw hndef hect j x m hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t0 hi hest hect j x m hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_sent t y x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.2.1 i t0 hi hest hect j x m hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_sent t y s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hect hcn hred
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ :=
        hCwndRed.2.2.1 i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t0 hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_wire t y _)
      obtain ⟨j, hji, hmid, hwhy⟩ := hCwndRed.2.2.2 i t0 hi'
      refine ⟨j, hji, ?_, ?_⟩
      · intro k hk1 hk2 t' hk
        rw [getElem?_snoc_lt (by omega)] at hk
        exact hmid k hk1 hk2 t' hk
      · rcases hwhy with ⟨t', c, pc, hj, hcn, hcw, hndef⟩ | ⟨t', hj⟩ | ⟨t', y0, hj⟩ | ⟨x, m, hj, hact, hece, hecn, hred⟩
        · exact Or.inl ⟨t', c, pc, by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [take_snoc_of_le (by omega)]; exact hcn, hcw,
            by rw [take_snoc_of_le (by omega)]; exact hndef⟩
        · exact Or.inr (Or.inl ⟨t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y0, by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rw [getElem?_snoc_lt (by omega)]; exact hj, hact, hece,
            by rw [take_snoc_of_le (by omega)]; exact hecn,
            by rw [take_snoc_of_le (by omega)]; exact hred⟩))
  · intro i _
    refine ⟨?_, ?_⟩
    · intro x m hi hact
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_received t y x m)
      have hi1 := hnp1 i x m hi' hact
      obtain ⟨k, t', hresp, hk⟩ := (hCloseRep i hi1).1 x m hi' hact
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
        by rw [getElem?_snoc_lt hltk, take_snoc_of_le (by omega)]; exact hk⟩
    · intro t0 c hi hc
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_wire t y _)
      have hi1 := hnp2 i t0 c hi' hc
      obtain ⟨k, t', hresp, hk⟩ := (hCloseRep i hi1).2 t0 c hi' hc
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
        by rw [getElem?_snoc_lt hltk]; exact hk⟩
  · intro i x m hi _ hact
    dsimp only
    intro hest hfin uOff hu hu_lt hup
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_received t y x m)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hfin hu hu_lt hup ⊢
    obtain ⟨k, t', n, hik, hkre, hk, hn⟩ := hnp3 i x m hi' hact hest hfin uOff hu hu_lt hup
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', n, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
  · unfold SendUrgentOk; rw [forall_snoc]; exact ⟨hSendUrg, trivial⟩
  · intro i x m hi
    dsimp only
    intro hba hwu hall j t0 n hji hj hack hnsyn hnrst hmid
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_sent t y x m)
    rw [getElem?_snoc_lt (by omega)] at hj
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hba hwu hall ⊢
    rw [take_snoc_of_le (by omega)]
    have hmid' : ∀ k, j < k → k < i → ∀ w o, tr[k]? = some (.sent w o) →
        !(w.seg.header.flags.ack && !w.seg.header.flags.syn && !w.seg.header.flags.rst) := by
      intro k hk1 hk2 w o hk
      exact hmid k hk1 hk2 w o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
    exact hWndUpd i x m hi' hba hwu hall j t0 n hji hj hack hnsyn hnrst hmid'
  · unfold UserCallsStateOk; rw [forall_snoc]; exact ⟨hUserState, trivial⟩
  · refine ⟨?_, ?_⟩
    · intro i t0 c hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_user t y t0 c)
      obtain ⟨ha, hb, hc⟩ := hOpen.1 i t0 c hi'
      refine ⟨?_, ?_, hc⟩
      · intro l hl
        obtain ⟨hnl, hs, hr⟩ := ha l hl
        refine ⟨hnl, ?_, ?_⟩
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hs x m hmem
          · simp only [List.mem_singleton] at hmem; exact absurd hmem.symm (ld_ne_sent t y x m)
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hr x m hmem
          · simp only [List.mem_singleton] at hmem; exact absurd hmem.symm (ld_ne_received t y x m)
      · intro b r hc0 hb0 hrem j x m hij hj hsyn hnosyn
        obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_sent t y x m)
        have hnosyn' : ∀ k, i < k → k < j → ∀ w n, tr[k]? = some (.sent w n) →
            w.seg.header.flags.syn = false := by
          intro k hk1 hk2 w n hk
          exact hnosyn k hk1 hk2 w n (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        obtain ⟨k, s, addr, hk1, hk2, hk, haddr⟩ := hb b r hc0 hb0 hrem j x m hij hj' hsyn hnosyn'
        exact ⟨k, s, addr, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
          fun n hn => haddr n (by rw [getElem?_snoc_lt hltj] at hn; exact hn)⟩
    · intro i t0 c err hi l b r hc0 hinv j x m hij hj hsyn
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_sent t y x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      obtain ⟨k, t', l', b', r', hkj, hk⟩ := hOpen.2 i t0 c err hi l b r hc0 hinv j x m hij hj' hsyn
      exact ⟨k, t', l', b', r', hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  · unfold PushOk; intro hpf; rw [forall_snoc]; exact ⟨hPush hpf, trivial⟩
  · refine ⟨?_, ?_⟩
    · intro i t0 c hi
      obtain ⟨_, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_report t y t0 _)
      exact hIcmp.1 i t0 c hi'
    · intro i t0 ic hi _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_icmp t y t0 ic)
      refine ⟨?_, ?_⟩
      · intro hsoft hfl hrep
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hfl hrep
        have hi1 := hnp4 i t0 ic hi' hsoft hfl hrep
        obtain ⟨t', ht'⟩ := (hIcmp.2 i t0 ic hi' hi1).1 hsoft hfl hrep
        exact ⟨t', by rw [getElem?_snoc_lt hi1]; exact ht'⟩
      · intro hsoft k hik hmid
        by_cases hltk : k < tr.length
        · have hi1 : i + 1 < tr.length := by omega
          have hmid' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := by
            intro j hj1 hj2
            obtain ⟨t', r, hj⟩ := hmid j hj1 hj2
            rw [getElem?_snoc_lt (by omega)] at hj
            exact ⟨t', r, hj⟩
          obtain ⟨hs1, hs2⟩ := (hIcmp.2 i t0 ic hi' hi1).2 hsoft k hik hmid'
          refine ⟨?_, ?_⟩
          · intro x m hk hrst
            rw [getElem?_snoc_lt hltk] at hk
            rw [take_snoc_of_le (Nat.le_of_lt hltk)]
            exact hs1 x m hk hrst
          · intro t' hk
            rw [getElem?_snoc_lt hltk] at hk
            exact hs2 t' hk
        · by_cases heqk : k = tr.length
          · subst heqk
            refine ⟨fun x m hk _ => by simp at hk, fun t' hk => by simp at hk⟩
          · have hge : (tr ++ [e]).length ≤ k := by simp; omega
            refine ⟨fun x m hk _ => (by rw [List.getElem?_eq_none hge] at hk; cases hk),
              fun t' hk => (by rw [List.getElem?_eq_none hge] at hk; cases hk)⟩
  · unfold IpFieldsOk; rw [forall_snoc]; exact ⟨hIpFields, trivial⟩
  -- 30. LossRecoveryOk (at i = tr.length, reactionEnd = tr.length + 1 contradicts hre!)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t0 y0 hi hre hep
      by_cases hlti : i < tr.length
      · rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hep ⊢
        obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hnp7 i t0 y0 hi hep
        have hre_le := reactionEnd_le_length tr i hlti
        exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
          by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
      · by_cases heqi : i = tr.length
        · subst heqi
          have hre_end : reactionEnd (tr ++ [Entry.lossDetected t y]) tr.length = tr.length + 1 := by
            unfold reactionEnd; have hdrop : (tr ++ [Entry.lossDetected t y]).drop (tr.length + 1) = [] := by
              rw [List.drop_eq_nil_iff]; simp
            simp [hdrop]
          rw [hre_end, List.length_append, List.length_singleton] at hre
          omega
        · have : (tr ++ [e]).length ≤ i := by simp; omega
          rw [List.getElem?_eq_none this] at hi; cases hi
    · intro i j s n x m ep hij hi hj hss hep hocc
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_received t y x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss hep
      rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
      rw [List.length_append, List.length_singleton]
      refine Nat.le_trans (Nat.le_of_eq ?_) (hLossRec.2.1 i j s n x m ep hij hi hj' hss hep hocc)
      congr 1
      rw [range_filter_snoc_lt tr.length _ (j - 1) (by omega) (fun k hk => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; omega)]
      apply List.filter_congr
      intro k hk
      rw [List.mem_range] at hk
      rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk),
        take_snoc_of_le (Nat.le_of_lt hlti)]
    · intro i x m hi hrep _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_received t y x m)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hnp8 i x m hi' hrep
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · intro i x m hi hrep k t0 c hrek hk hcub hmid pc hpc
      obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (ld_ne_cong t y t0 c)
      have hlti : i < tr.length := by have := reactionEnd_gt (tr ++ [Entry.lossDetected t y]) i; omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      rw [reactionEnd_snoc_nonReaction tr e i hlti hnr] at hrek
      rw [take_snoc_of_le (Nat.le_of_lt hltk)] at hcub hpc
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ j →
               ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro j hj1 hj2 e' hj
        have hm := hmid j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
        cases e' with
        | congestion t' c' =>
          intro hle pc' hpc'
          exact hm (by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hle) pc'
            (by rw [take_snoc_of_le (by omega)]; exact hpc')
        | _ => exact hm
      exact hLossRec.2.2.2.1 i x m hi hrep k t0 c hrek hk' hcub hmid' pc hpc
    · intro i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hocc
      dsimp only
      intro hmid
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_received t y x' m')
      have hlti : i < tr.length := by omega
      have hlti' : i' < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [getElem?_snoc_lt hlti'] at hi'
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      rw [take_snoc_of_le (Nat.le_of_lt hlti')] at hss
      rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
      have hre_eq := reactionEnd_snoc_nonReaction tr e j hltj hnr
      have hre_le := reactionEnd_le_length tr j hltj
      have hre_pos : 0 < reactionEnd tr j := Nat.lt_of_le_of_lt (Nat.zero_le _) (reactionEnd_gt tr j)
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by omega
      rw [hre_eq] at hmid ⊢
      have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ k →
               ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro k hk1 hk2 e' hk
        have hm := hmid k hk1 hk2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        cases e' with
        | congestion t' c' =>
          intro hle pc' hpc'
          exact hm (by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hle) pc'
            (by rw [take_snoc_of_le (by omega)]; exact hpc')
        | _ => exact hm
      rw [maxSmssInRange_snoc_of_lt tr e i' (reactionEnd tr j - 1) hhi_lt,
        List.length_append, List.length_singleton]
      have hflt : (List.range (tr.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ reactionEnd tr j - 1)) =
          (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ reactionEnd tr j - 1)) :=
        range_filter_snoc_lt tr.length _ (reactionEnd tr j - 1) hhi_lt (fun k hk => (of_decide_eq_true hk).2)
      rw [hflt]
      refine Nat.le_trans (Nat.le_of_eq ?_)
        (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc hmid')
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [List.mem_filter] at hk
      have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
      rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
    · intro i t0 y0 hi hre
      dsimp only
      intro hcond
      by_cases hlti : i < tr.length
      · rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcond ⊢
        obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := hnp9 i t0 y0 hi hcond
        have hre_le := reactionEnd_le_length tr i hlti
        exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
          by rw [getElem?_snoc_lt (by omega)]; exact hk, hpc, hcw, hss, hcw2, hss2⟩
      · by_cases heqi : i = tr.length
        · subst heqi
          have hre_end : reactionEnd (tr ++ [Entry.lossDetected t y]) tr.length = tr.length + 1 := by
            unfold reactionEnd; have hdrop : (tr ++ [Entry.lossDetected t y]).drop (tr.length + 1) = [] := by
              rw [List.drop_eq_nil_iff]; simp
            simp [hdrop]
          rw [hre_end, List.length_append, List.length_singleton] at hre
          omega
        · have : (tr ++ [e]).length ≤ i := by simp; omega
          rw [List.getElem?_eq_none this] at hi; cases hi
    · intro i s n ep r hi hss hep hmin
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_sent t y s n)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss hep hmin
      rw [List.length_append, List.length_singleton]
      refine Nat.le_trans (Nat.le_of_eq ?_) (hLossRec.2.2.2.2.2.2 i s n ep r hi' hss hep hmin)
      congr 1
      rw [List.range_succ, List.filter_append]
      simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
      apply List.filter_congr
      intro k hk
      rw [List.mem_range] at hk
      rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk)]
  · intro i j x m hij hj
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ld_ne_sent t y x m)
    have hlti : i < tr.length := by omega
    obtain ⟨hs, hr⟩ := hLocalAddr i j x m hij hj'
    exact ⟨fun w n hi => hs w n (by rw [getElem?_snoc_lt hlti] at hi; exact hi),
      fun w n hi => hr w n (by rw [getElem?_snoc_lt hlti] at hi; exact hi)⟩
  · intro x m hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hRetRoute x m hmem
    · simp only [List.mem_singleton] at hmem; exact absurd hmem.symm (ld_ne_received t y x m)
  · unfold SendDataOk; rw [forall_snoc]; exact ⟨hSendData, trivial⟩
  · unfold SendAfterCloseOk; rw [forall_snoc]; exact ⟨hSendAfterClose, trivial⟩
  · unfold FinAfterCloseOk; rw [forall_snoc]; exact ⟨hFinAfterClose, trivial⟩
  · unfold AbortCallOk; rw [forall_snoc]; exact ⟨hAbortCall, fun _ => trivial⟩
  · unfold ReceiveDataOk; rw [forall_snoc]; exact ⟨hRecvData, trivial⟩
  · intro i t0 hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_wire t y _)
    rw [hproj, take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hAbortClose i t0 hi' with
      ⟨j, hji, t', hj⟩ | ⟨j, hji, t', bs, err, hj, hrx, htx, hrxs⟩ |
      ⟨j, hji, t', ic, hj, hh, hfl⟩ | ⟨j, hji, t', hj, hlen⟩ | ⟨j, hji, t', hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
    · exact Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩
    · exact Or.inr (Or.inl ⟨j, hji, t', bs, err, by rw [getElem?_snoc_lt (by omega)]; exact hj, hrx, htx, hrxs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hji, t', ic, by rw [getElem?_snoc_lt (by omega)]; exact hj, hh,
        by rw [take_snoc_of_le (by omega)]; exact hfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlen⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))))
    · have hjl := TcpProtoSpec.lt_of_inResponse hji
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
        by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hab⟩))))
  · unfold RefusedOk; rw [forall_snoc]; exact ⟨hRefused, trivial⟩
  · refine ⟨?_, ?_⟩
    · intro i t0 hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_wire t y _)
      obtain ⟨j, t', hij, hj, hlive⟩ := hCloseCall.1 i t0 hi'
      exact ⟨j, t', hij, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlive⟩
    · intro i t0 hi hlive hph
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_user t y t0 .close)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hlive hph ⊢
      obtain ⟨hi1, hi2⟩ := hnp5 i t0 hi' hlive hph
      obtain ⟨ha, hb⟩ := hCloseCall.2 i t0 hi' hlive hph
      refine ⟨fun _ => ?_, fun hq _ => ?_⟩
      · obtain ⟨k, t', hresp, hk⟩ := ha hi1
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
      · obtain ⟨k, t', hresp, hk⟩ := hb hq (hi2 hq)
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
  · unfold LossDetectedOk; rw [forall_snoc]; exact ⟨hLossDet, hloss_ok⟩
  · unfold SynRequiresOpenOk; rw [forall_snoc]; exact ⟨hSynReq, trivial⟩
  · refine ⟨?_, ?_⟩
    · intro i t0 hi hexp
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_timer t y t0)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      have hi2 := hnp11 i t0 hi' hexp
      obtain ⟨ha, hb⟩ := hUserTimeout.1 i t0 hi' hexp
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · obtain ⟨k, t', hresp, hk, hnos⟩ := ha (by omega)
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk, fun j hj1 hj2 x m hj => ?_⟩
        rw [getElem?_snoc_lt (by omega)] at hj
        exact hnos j hj1 hj2 x m hj
      · obtain ⟨k, t', hresp, hk⟩ := hb hi2
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
    · intro i t0 hi hexp _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_wire t y _)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      obtain ⟨k, t', hk, hresp⟩ := hnp12 i t0 hi' hexp
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
      rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
      · exact Or.inl (by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hri)
      · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
          by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hr1,
          by rw [inResponse_snoc_of_le tr e j k (Nat.le_of_lt hltk)]; exact hr2⟩
  · intro i t0 r hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ld_ne_report t y t0 r)
    have hsound := hRepSound i t0 r hi'
    cases r with
    | closedNormally =>
      obtain ⟨j, tc, c, hresp, hj, hc⟩ := hsound
      have hji := lt_of_inResponse hresp
      exact ⟨j, tc, c, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj, hc⟩
    | aborted =>
      rcases hsound with ⟨j, x, m, hresp, hj, hact⟩ | ⟨j, tc, hresp, hj⟩ | ⟨j, tc, hresp, hj⟩ |
        ⟨j, tu, hresp, hj⟩ | ⟨j, trc, hresp, hj⟩
      · have hji := lt_of_inResponse hresp
        exact Or.inl ⟨j, x, m, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj, hact⟩
      · have hji := lt_of_inResponse hresp
        exact Or.inr (Or.inl ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)
      · have hji := lt_of_inResponse hresp
        exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))
      · have hji := lt_of_inResponse hresp
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)))
      · have hji := lt_of_inResponse hresp
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)))
    | refused =>
      obtain ⟨j, x, m, hresp, hj, hact, hph⟩ := hsound
      have hji := lt_of_inResponse hresp
      exact ⟨j, x, m, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj, hact,
        by rw [take_snoc_of_le (by omega)]; exact hph⟩
    | closing =>
      obtain ⟨j, tu, hresp, hj, hph, hq⟩ := hsound
      have hji := lt_of_inResponse hresp
      exact ⟨j, tu, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hph,
        by rw [take_snoc_of_le (by omega)]; exact hq⟩
    | urgent n =>
      obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, hu, hlt, hup, hn⟩ := hsound
      exact ⟨j, x, m, hji, by rw [reactionEnd_snoc_nonReaction tr e j (by omega) hnr]; exact hire,
        by rw [getElem?_snoc_lt (by omega)]; exact hj, hact,
        by rw [take_snoc_of_le (by omega)]; exact hest,
        by rw [take_snoc_of_le (by omega)]; exact hfin,
        uOff, by rw [take_snoc_of_le (by omega)]; exact hu,
        by rw [take_snoc_of_le (by omega)]; exact hlt,
        by rw [take_snoc_of_le (by omega)]; exact hup,
        by rw [take_snoc_of_le (by omega)]; exact hn⟩
    | icmp ipv6 typ code =>
      obtain ⟨j, ti, ic, hresp, hj, h1, h2, h3, h4, h5⟩ := hsound
      have hji := lt_of_inResponse hresp
      exact ⟨j, ti, ic, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj, h1, h2, h3, h4,
        by rw [take_snoc_of_le (by omega)]; exact h5⟩
    | excessiveRetransmission =>
      rw [take_snoc_of_le (Nat.le_of_lt hlti)]
      exact hsound
    | userTimeout =>
      rcases hsound with ⟨j, te, hresp, hj, hexp⟩ | ⟨j, tc, hresp, hj, hexp⟩
      · have hji := lt_of_inResponse hresp
        exact Or.inl ⟨j, te, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj,
          by rw [take_snoc_of_le (by omega)]; exact hexp⟩
      · have hji := lt_of_inResponse hresp
        exact Or.inr ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj,
          by rw [take_snoc_of_le (by omega)]; exact hexp⟩

  · exact timestampOfferOk_snoc (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) hTsOffer

#print axioms validTraceUntimed_snoc_cwndReduced
#print axioms endpointTraceUntimed_snoc_lossDetected

end TcpLayerTopDataRfcLoss
