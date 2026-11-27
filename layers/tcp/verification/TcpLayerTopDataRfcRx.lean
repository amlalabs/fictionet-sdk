import TcpLayerTopDataRfc

/-! # Frozen RFC trace snoc preservation lemmas for incoming `.received x m`

Invariant-independent lemmas on `TcpProtoSpec` (`rfc/tcp`) and `RfcFormTcp`:
* `validTraceUntimed_snoc_received`: appending `.received x` to a protocol log
  preserves `ValidTraceUntimed`.
* `endpointTraceUntimed_snoc_received`: appending `.received x m` to a live
  endpoint log (`ended (proj tr) = false`) with `NoPendingEndpointObligations`
  preserves all 44 conjuncts of `EndpointTraceUntimed`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcRx

variable {Message : Type}

/-! ## Protocol-level `withPrefix`, `rxs`, `txs`, `TimesOk`, `AckCountOk` snoc lemmas -/

theorem withPrefixAux_append (acc l1 l2 : List Event) :
    withPrefixAux acc (l1 ++ l2) = withPrefixAux acc l1 ++ withPrefixAux (acc ++ l1) l2 := by
  induction l1 generalizing acc with
  | nil => simp [withPrefixAux]
  | cons a t ih =>
    simp only [List.cons_append, withPrefixAux, List.append_assoc, List.singleton_append]
    rw [ih (acc ++ [a])]
    simp only [List.append_assoc, List.singleton_append]

theorem withPrefix_snoc (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  unfold withPrefix
  rw [withPrefixAux_append]
  simp [withPrefixAux]

theorem mem_withPrefix_of_mem {p : List Event} {e : Event} (h : e ∈ p) :
    ∃ pre, (pre, e) ∈ withPrefix p := by
  induction p using List.reverseRecOn with
  | nil => cases h
  | append_singleton l a ih =>
    rw [withPrefix_snoc]
    rcases List.mem_append.mp h with h | h
    · obtain ⟨pre, hpre⟩ := ih h
      exact ⟨pre, List.mem_append_left _ hpre⟩
    · simp only [List.mem_singleton] at h; subst h
      exact ⟨l, List.mem_append_right _ List.mem_cons_self⟩

theorem not_mem_closed_of_ended_false {p : List Event} (hend : ended p = false)
    (t : Nat) (c : CloseCause) : Event.closed t c ∉ p := by
  intro hmem
  obtain ⟨pre, hpre⟩ := mem_withPrefix_of_mem hmem
  have htrue : ended p = true := by
    unfold ended
    rw [List.any_eq_true]
    exact ⟨(pre, .closed t c), hpre, rfl⟩
  rw [hend] at htrue
  cases htrue

theorem proj_snoc_received (tr : List (Entry Message)) (x : Rx) (m : RecvMore) :
    proj (tr ++ [.received x m]) = proj tr ++ [.received x] := by
  rw [proj_append]; rfl

theorem rxs_append (xs ys : List Event) : rxs (xs ++ ys) = rxs xs ++ rxs ys := by
  unfold rxs; exact List.filterMap_append

theorem rxs_snoc_received (p : List Event) (x : Rx) :
    rxs (p ++ [.received x]) = rxs p ++ [x] := by
  rw [rxs_append]; rfl

theorem txs_append (xs ys : List Event) : txs (xs ++ ys) = txs xs ++ txs ys := by
  unfold txs; exact List.filterMap_append

theorem txs_snoc_received (p : List Event) (x : Rx) :
    txs (p ++ [.received x]) = txs p := by
  rw [txs_append]; simp [txs, Event.tx?]

theorem ourSyns_snoc_received (p : List Event) (x : Rx) :
    ourSyns (p ++ [.received x]) = ourSyns p := by
  unfold ourSyns; rw [txs_snoc_received]

theorem bytesSent_snoc_received (p : List Event) (x : Rx) (t : Nat) :
    bytesSent (p ++ [.received x]) t = bytesSent p t := by
  unfold bytesSent; rw [txs_snoc_received]

theorem timesOk_snoc (p : List Event) (e : Event) (h : TimesOk p)
    (ht : ∀ last, p.getLast? = some last → last.time ≤ e.time) :
    TimesOk (p ++ [e]) := by
  induction p with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      exact ⟨ht a rfl, trivial⟩
    | cons b t' =>
      simp only [List.cons_append, TimesOk] at h ⊢
      exact ⟨h.1, ih h.2 (fun last hl => ht last (by simpa [List.getLast?_cons_cons] using hl))⟩

theorem acksSpent_snoc_received (a : Agreed) (p : List Event) (x : Rx) :
    acksSpent a (p ++ [.received x]) = acksSpent a p := by
  unfold acksSpent
  rw [withPrefix_snoc, List.filter_append]
  simp

theorem ackCountOk_snoc_received (a : Agreed) (p : List Event) (x : Rx)
    (h : AckCountOk a p) :
    AckCountOk a (p ++ [.received x]) := by
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · intro n
    by_cases hn : n ≤ p.length
    · rw [List.take_append_of_le_length hn]; exact h1 n
    · have hge : (p ++ [Event.received x]).length ≤ n := by simp; omega
      rw [List.take_of_length_le hge, acksSpent_snoc_received, rxs_snoc_received,
        List.length_append, List.length_singleton]
      have hlen := h1 p.length
      rw [List.take_length] at hlen
      omega
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with hpe | rfl
    · exact h2 pe hpe
    · trivial

theorem validTraceUntimed_snoc_received {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {x : Rx}
    (h : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hports : ConnectionPortsOk (p ++ [.received x]))
    (hcap : ∀ cap, (cfgOf secret).maxSndWndCap = some cap →
      (sndState a (p ++ [.received x])).maxWnd ≤ cap ∧ cap ≤ 65535 * 2 ^ maxShift)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ x.t)
    (hev : EventOk net (cfgOf secret) a (p, .received x)) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  rcases h with ⟨_, hm1, hm2, _, hp1, hp2, hTimes, hTsClk, hIsnClk, hAckCnt, hEvs⟩
  refine ⟨hports, hm1, hm2, hcap, hp1, hp2, timesOk_snoc p (.received x) hTimes htime, ?_, ?_,
    ackCountOk_snoc_received a p x hAckCnt, ?_⟩
  · rw [txs_snoc_received]
    intro hts
    have := hTsClk hts
    have hfn : bytesSent (p ++ [.received x]) = bytesSent p :=
      funext (bytesSent_snoc_received p x)
    rw [hfn]; exact this
  · rw [ourSyns_snoc_received]; exact hIsnClk
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with hpe | rfl
    · exact hEvs pe hpe
    · exact hev

/-! ## `EndpointTraceUntimed` snoc preservation for `.received x m` -/

private theorem rx_ne_sent (x : Rx) (m : RecvMore) (s : Tx) (n : SendMore) :
    (Entry.received x m : Entry Message) ≠ .sent s n := by intro h; cases h

private theorem rx_ne_rtt (x : Rx) (m : RecvMore) (t r : Nat) :
    (Entry.received x m : Entry Message) ≠ .rtt t r := by intro h; cases h

private theorem rx_ne_timer (x : Rx) (m : RecvMore) (t : Nat) :
    (Entry.received x m : Entry Message) ≠ .timerExpired t := by intro h; cases h

private theorem rx_ne_wire (x : Rx) (m : RecvMore) (ev : Event) :
    (Entry.received x m : Entry Message) ≠ .wire ev := by intro h; cases h

private theorem rx_ne_cong (x : Rx) (m : RecvMore) (t : Nat) (c : CongestionVars) :
    (Entry.received x m : Entry Message) ≠ .congestion t c := by intro h; cases h

private theorem rx_ne_report (x : Rx) (m : RecvMore) (t : Nat) (r : Report) :
    (Entry.received x m : Entry Message) ≠ .report t r := by intro h; cases h

private theorem rx_ne_icmp (x : Rx) (m : RecvMore) (t : Nat) (ic : IcmpError Message) :
    (Entry.received x m : Entry Message) ≠ .icmp t ic := by intro h; cases h

private theorem rx_ne_loss (x : Rx) (m : RecvMore) (t : Nat) (y : UInt32) :
    (Entry.received x m : Entry Message) ≠ .lossDetected t y := by intro h; cases h

private theorem rx_ne_user (x : Rx) (m : RecvMore) (t : Nat) (c : UserCall) :
    (Entry.received x m : Entry Message) ≠ .user t c := by intro h; cases h

private theorem rx_ne_refused (x : Rx) (m : RecvMore) (t : Nat) (c : UserCall) (e : CallError) :
    (Entry.received x m : Entry Message) ≠ .refused t c e := by intro h; cases h

private theorem reactionEnd_snoc_at_end (tr : List (Entry Message)) (e : Entry Message) :
    reactionEnd (tr ++ [e]) tr.length = tr.length + 1 := by
  unfold reactionEnd
  have hdrop : (tr ++ [e]).drop (tr.length + 1) = [] := by
    rw [List.drop_eq_nil_iff]; simp
  simp [hdrop]

/-- Core preservation lemma for an incoming segment `.received x m`: appending
`.received x m` to a live endpoint log (`ended (proj tr) = false`) with
`NoPendingEndpointObligations` preserves all 44 conjuncts of
`EndpointTraceUntimed`, parameterized by:
* protocol validity `ValidTraceUntimed` on `proj tr ++ [.received x]`
* timestamp monotonicity (`∀ y ∈ tr, y.time ≤ x.t`)
* local IP address matching `net.localAddress` (`m.localAddress = net.localAddress`)
* return-route option backing (`x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood`)
* the two new-ACK congestion/recovery window bounds at `j = tr.length` (vacuous
  when `x` does not advance `SND.UNA`). -/
theorem endpointTraceUntimed_snoc_received {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {x : Rx} {m : RecvMore}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (htsTw : timeWait a (proj tr) = true → x.d.timestampOffer = tsOfferSetting a tr reopened)
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x)
    (hend : ended (proj tr) = false)
    (htime : ∀ y ∈ tr, y.time ≤ x.t)
    (hValid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.received x]))
    (hlocal : m.localAddress = net.localAddress)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hno_abort : tr.any Entry.abortCall = false)
    (hsyn_req : phase a (proj tr) = .start → x.d.action = .process →
      listening tr = true ∨ reopened = true ∧ tr.all Entry.setting = true)
    (hca_new : ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
        lt32 y (sndState a (proj tr ++ [.received x])).una = true) →
      (((List.range tr.length).filter (fun k => decide (i < k))).map fun k =>
        match tr[k]?, congestionNow (tr.take k) with
        | some (.congestion _ c), some pc =>
          if cubicOn (tr.take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a (tr.take k) = true then c.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange tr i (tr.length - 1))
    (hloss_rec5_new : ∀ i s n rx0 m0, i < tr.length → tr[i]? = some (.received rx0 m0) →
      repairs a (tr.take i) rx0 = true →
      ∀ i', i < i' → i' < tr.length → tr[i']? = some (.sent s n) →
      streamSend a (proj (tr.take i')) s.seg = true →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
        lt32 y (sndState a (proj tr ++ [.received x])).una = true) →
      (∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
        (match e' with
         | .lossDetected _ _ | .timerExpired _ => False
         | .congestion _ c' =>
             reactionEnd tr i ≤ k →
             ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
         | _ => True)) →
      (((List.range tr.length).filter (fun k => decide (i' < k))).map fun k =>
        match tr[k]?, congestionNow (tr.take k) with
        | some (.congestion _ c), some pc => if cubicOn (tr.take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange tr i' (tr.length - 1)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened := by
  let e : Entry Message := .received x m
  have hnr : e.isReaction = false := rfl
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsNew, _,
     hRttClear, hRetrans, hTimeoutResend, hRttSamples, hRttPerRtt,
     hR1, hR2, hTimeoutClose, hKeepAlive,
     hCongRec, hCaPerRtt, hCwndBound, hEceTimer, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWndUpd,
     hUserState, hOpen, hPush, hIcmp, hIpFields, hLossRec, hLocalAddr, hRetRoute,
     hSendData, hSendAfterClose, hFinAfterClose, hAbortCall, hRecvData,
     hAbortClose, hRefused, hCloseCall, hLossDet, hSynReq, hUserTimeout, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hnp with ⟨hnp1, hnp2, hnp3, hnp4, hnp5, hnp6, hnp7, hnp8, hnp9, hnp10, hnp11, hnp12⟩
  refine ⟨?_, ?_, hCfgV, hTsNew, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. ShapeOk
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hShape y hy
    · simp only [List.mem_singleton] at hy; subst hy; trivial
  -- 2. EntryTimesOk
  · intro i j hij y1 y2 hi hj
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hltj] at hj
      exact hTimes i j hij y1 y2 hi hj
    · by_cases heqj : j = tr.length
      · subst heqj
        simp at hj; subst hj
        rw [getElem?_snoc_lt hij] at hi
        exact htime y1 (List.mem_of_getElem? hi)
      · have : (tr ++ [e]).length ≤ j := by simp; omega
        rw [List.getElem?_eq_none this] at hj; cases hj
  -- 5. ValidTraceUntimed
  · rw [proj_snoc_received]; exact hValid'
  -- 6. RttClearOk
  · unfold RttClearOk; rw [forall_snoc]; exact ⟨hRttClear, trivial⟩
  -- 7. RetransmitTimingOk
  · unfold RetransmitTimingOk; rw [forall_snoc]; exact ⟨hRetrans, trivial⟩
  -- 8. TimeoutResendOk
  · intro i j t hij hi hout
    dsimp only
    intro s n hj hsack hmid hltuna hdata hret z hz
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (rx_ne_sent x m s n)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hout hsack hltuna
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hltuna hret hz
    have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = [] := by
      intro k hk1 hk2 r m' hk hact
      exact hmid k hk1 hk2 r m' (by rw [getElem?_snoc_lt (by omega)]; exact hk) hact
    obtain ⟨k, y, n', hk1, hk2, hk, hss, hocc⟩ :=
      hTimeoutResend i j t hij hi hout s n hj' hsack hmid' hltuna hdata hret z hz
    exact ⟨k, y, n', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
      by rw [take_snoc_of_le (by omega)]; exact hss, hocc⟩
  -- 9. RttSamplesOk
  · intro k t r hk
    obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (rx_ne_rtt x m t r)
    obtain ⟨j, rx0, m0, hjk, htrig, hno, hacks, hdisj⟩ := hRttSamples k t r hk'
    refine ⟨j, rx0, m0, hjk, ?_, ?_, ?_, ?_⟩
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
  -- 10. RttPerRttOk (j < tr.length via hnp10; j = tr.length impossible since reactionEnd = length!)
  · intro i j s n rx0 m0 hij hre hi hj hss hso hocc hsampling
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_lt hltj] at hj
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso hocc
      rw [take_snoc_of_le (by omega)] at hocc
      have hsamp := (rttSamplingPossible_append a tr [e] i j hltj).mp hsampling
      obtain ⟨k, hik, hkre, t, r, hk⟩ := hnp10 i j s n rx0 m0 hij hi hj hss hso hocc hsamp
      have hre_le := reactionEnd_le_length tr j hltj
      exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr e j hltj hnr]; exact hkre,
        t, r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · by_cases heqj : j = tr.length
      · subst heqj
        rw [reactionEnd_snoc_at_end, List.length_append, List.length_singleton] at hre
        omega
      · have : (tr ++ [e]).length ≤ j := by simp; omega
        rw [List.getElem?_eq_none this] at hj; cases hj
  -- 11. R1Ok
  · intro i j s1 n1 z n2 y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (rx_ne_sent x m z n2)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss1
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss2 hreach hpa ⊢
    have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
        streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false := by
      intro k hk1 hk2 w o hk hssk
      exact hmid k hk1 hk2 w o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        (by rw [take_snoc_of_le (by omega)]; exact hssk)
    obtain ⟨⟨k1, t1, hk1a, hk1b, hk1⟩, hrep⟩ := hR1 i j s1 n1 z n2 y hij hi hj' hss1 hocc1 hss2 hocc2 hreach hpa hmid'
    refine ⟨⟨k1, t1, hk1a, hk1b, by rw [getElem?_snoc_lt (by omega)]; exact hk1⟩, fun hron => ?_⟩
    obtain ⟨k2, t2, hk2a, hk2b, hk2⟩ := hrep hron
    have hltk2 : k2 < tr.length := Nat.lt_trans hk2a.1 hltj
    have hss_snoc : sameStall a (tr ++ [Entry.received x m]) y k2 j := by
      obtain ⟨hk2j, h1, h2⟩ := hk2a
      refine ⟨hk2j, fun l hl1 hl2 => ?_, fun l r m' hl1 hl2 hl hack hact => ?_⟩
      · rw [take_snoc_of_le (by omega), take_snoc_of_le (Nat.le_of_lt hltj)]
        exact h1 l hl1 hl2
      · rw [getElem?_snoc_lt (by omega)] at hl
        rw [take_snoc_of_le (by omega), take_snoc_of_le (by omega)]
        exact h2 l r m' hl1 hl2 hl hack hact
    exact ⟨k2, t2, hss_snoc, by rw [take_snoc_of_le (Nat.le_of_lt hltk2)]; exact hk2b,
      by rw [getElem?_snoc_lt hltk2]; exact hk2⟩
  -- 12. R2Ok
  · refine ⟨?_, ?_⟩
    · intro j z n hj hss y hocc hout r2 hr2
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (rx_ne_sent x m z n)
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss hout hr2 ⊢
      exact hR2.1 j z n hj' hss y hocc hout r2 hr2
    · intro i t hi _ y hy r2 hr2 hreach hpa
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_timer x m t)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hy hr2 hreach hpa
      have hi1 := hnp6 i t hi' y hy r2 hr2 hreach hpa
      obtain ⟨k, t', hresp, hk⟩ := hR2.2 i t hi' hi1 y hy r2 hr2 hreach hpa
      have hltk : k < tr.length := by
        rcases hk with hk | ⟨_, _, hk⟩ <;> exact (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp, ?_⟩
      rcases hk with hk | ⟨hp, hpo, hk⟩
      · exact Or.inl (by rw [getElem?_snoc_lt hltk]; exact hk)
      · exact Or.inr ⟨by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hp,
          by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hpo,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
  -- 13. TimeoutCloseOk
  · intro i t cause hcause hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_wire x m _)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hTimeoutClose i t cause hcause hi' with ⟨j, te, y, r2, hresp, hj, hrest⟩ | h2 | h3
    · have hji := lt_of_inResponse hresp
      exact Or.inl ⟨j, te, y, r2,
        by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hrest⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  -- 14. KeepAliveOk
  · unfold KeepAliveOk; rw [forall_snoc]; exact ⟨hKeepAlive, trivial⟩
  -- 15. CongestionRecordsOk
  · exact hCongRec.snoc_nonSend_nonRecord (rx_ne_sent x m) (rx_ne_cong x m)
  -- 16. CaPerRttOk (j < tr.length from hCaPerRtt; j = tr.length from hca_new)
  · intro i j s n rx0 m0 hij hi hj hss hocc
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_lt hltj] at hj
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
      refine Nat.le_trans (Nat.le_of_eq ?_) (hCaPerRtt i j s n rx0 m0 hij hi hj hss hocc)
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [List.mem_filter] at hk
      have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
      rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
    · by_cases heqj : j = tr.length
      · subst heqj
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq, Entry.received.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        rw [getElem?_snoc_lt hij] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hij)] at hss
        rw [take_snoc_of_le (Nat.le_refl _), List.take_length] at hocc
        have htake_all : (tr ++ [e]).take (tr.length + 1) = tr ++ [e] := by
          rw [List.take_of_length_le (by simp)]
        rw [htake_all, proj_snoc_received] at hocc
        dsimp only
        rw [reactionEnd_snoc_at_end]
        have hsub : tr.length + 1 - 1 = tr.length := by omega
        rw [hsub, List.length_append, List.length_singleton]
        have hmax_eq : maxSmssInRange (tr ++ [Entry.received x m]) i tr.length = maxSmssInRange tr i (tr.length - 1) := by
          unfold maxSmssInRange
          rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
            List.filterMap_append]
          simp only [List.filter_cons, List.filter_nil, hij, Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            List.append_nil]
          congr 1
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr
            intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]
          apply List.filterMap_congr
          intro k hk
          rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1]
        rw [hmax_eq]
        refine Nat.le_trans (Nat.le_of_eq ?_) (hca_new i s n hij hi hss hocc)
        rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
        simp only [List.filter_cons, List.filter_nil, hij, Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Nat.add_zero]
        have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k)) := by
          apply List.filter_congr
          intro k hk; rw [List.mem_range] at hk
          simp [Nat.le_of_lt hk]
        rw [hflt_eq]
        congr 1
        apply List.map_congr_left
        intro k hk
        rw [List.mem_filter, List.mem_range] at hk
        rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
        rfl
      · have : (tr ++ [e]).length ≤ j := by simp; omega
        rw [List.getElem?_eq_none this] at hj; cases hj
  -- 17. CwndBoundOk
  · unfold CwndBoundOk; rw [forall_snoc]; exact ⟨hCwndBound, trivial⟩
  -- 18. EceTimerOk
  · refine ⟨?_, ?_⟩
    · intro i rx0 m0 hi hact hece hecn hred c hcn hcw j s n hij hj hnew
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (rx_ne_sent x m s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew
      obtain ⟨k, t, hk1, hk2, hk, hdt⟩ := hEceTimer.1 i rx0 m0 hi hact hece hecn hred c hcn hcw j s n hij hj' hnew
      have hre_le := reactionEnd_le_length tr i hlti
      refine ⟨k, t, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, ?_⟩
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_nonReaction tr e i hlti hnr, take_snoc_of_le hre_le]
      exact hdt
    · intro i rx0 m0 hi hact hece hecn hred c hcn hcw k t hik hk hno
      obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (rx_ne_timer x m t)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      have hno' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True) := by
        intro j hj1 hj2 e' hj
        exact hno j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
      have hdt := hEceTimer.2 i rx0 m0 hi hact hece hecn hred c hcn hcw k t hik hk' hno'
      have hre_le := reactionEnd_le_length tr i hlti
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_nonReaction tr e i hlti hnr, take_snoc_of_le hre_le]
      exact hdt
  -- 19. EcnResponseOk
  · intro i rx0 m0 pc hi hact hece hest hecn hcn hred j s n hij hj hss hdata
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (rx_ne_sent x m s n)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hcn hred ⊢
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
    obtain ⟨k, t', c, hk1, hk2, hk, hss2, hcw2⟩ :=
      hEcnResp i rx0 m0 pc hi hact hece hest hecn hcn hred j s n hij hj' hss hdata
    exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hss2, hcw2⟩
  -- 20. CwndReducedOk
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t c pc hi hcn hltcw hndef hect j s n hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (rx_ne_sent x m s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcn hndef hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.1 i t c pc hi hcn hltcw hndef hect j s n hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t hi hest hect j s n hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (rx_ne_sent x m s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.2.1 i t hi hest hect j s n hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i rx0 m0 pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (rx_ne_sent x m s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hect hcn hred
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ :=
        hCwndRed.2.2.1 i rx0 m0 pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_wire x m _)
      obtain ⟨j, hji, hmid, hwhy⟩ := hCwndRed.2.2.2 i t hi'
      refine ⟨j, hji, ?_, ?_⟩
      · intro k hk1 hk2 t' hk
        rw [getElem?_snoc_lt (by omega)] at hk
        exact hmid k hk1 hk2 t' hk
      · rcases hwhy with ⟨t', c, pc, hj, hcn, hcw, hndef⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨rx0, m0, hj, hact, hece, hecn, hred⟩
        · exact Or.inl ⟨t', c, pc, by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [take_snoc_of_le (by omega)]; exact hcn, hcw,
            by rw [take_snoc_of_le (by omega)]; exact hndef⟩
        · exact Or.inr (Or.inl ⟨t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rx0, m0, by rw [getElem?_snoc_lt (by omega)]; exact hj, hact, hece,
            by rw [take_snoc_of_le (by omega)]; exact hecn,
            by rw [take_snoc_of_le (by omega)]; exact hred⟩))
  -- 21. CloseReportOk (i + 1 < tr.length + 1 -> i < tr.length; discharged by hnp1 / hnp2!)
  · intro i hi_lt
    have hlti : i < tr.length := by simp at hi_lt; omega
    refine ⟨?_, ?_⟩
    · intro rx0 m0 hi hact
      rw [getElem?_snoc_lt hlti] at hi
      have hi1 := hnp1 i rx0 m0 hi hact
      obtain ⟨k, t, hresp, hk⟩ := (hCloseRep i hi1).1 rx0 m0 hi hact
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      exact ⟨k, t, by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
        by rw [getElem?_snoc_lt hltk, take_snoc_of_le (by omega)]; exact hk⟩
    · intro t c hi hc
      rw [getElem?_snoc_lt hlti] at hi
      have hi1 := hnp2 i t c hi hc
      obtain ⟨k, t', hresp, hk⟩ := (hCloseRep i hi1).2 t c hi hc
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
        by rw [getElem?_snoc_lt hltk]; exact hk⟩
  -- 22. UrgentReportOk (i < tr.length via hnp3; i = tr.length impossible since reactionEnd = length!)
  · intro i rx0 m0 hi hre hact
    dsimp only
    intro hest hfin uOff hu hu_lt hup
    by_cases hlti : i < tr.length
    · rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hfin hu hu_lt hup ⊢
      obtain ⟨k, t, n, hik, hkre, hk, hn⟩ := hnp3 i rx0 m0 hi hact hest hfin uOff hu hu_lt hup
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t, n, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
    · by_cases heqi : i = tr.length
      · subst heqi
        rw [reactionEnd_snoc_at_end, List.length_append, List.length_singleton] at hre
        omega
      · have : (tr ++ [e]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  -- 23. SendUrgentOk
  · unfold SendUrgentOk; rw [forall_snoc]; exact ⟨hSendUrg, trivial⟩
  -- 24. WindowUpdateBackedOk
  · intro i s n hi
    dsimp only
    intro hba hwu hall j t n' hji hj hack hnsyn hnrst hmid
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_sent x m s n)
    rw [getElem?_snoc_lt (by omega)] at hj
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hba hwu hall ⊢
    rw [take_snoc_of_le (by omega)]
    have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) := by
      intro k hk1 hk2 y o hk
      exact hmid k hk1 hk2 y o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
    exact hWndUpd i s n hi' hba hwu hall j t n' hji hj hack hnsyn hnrst hmid'
  -- 25. UserCallsStateOk
  · unfold UserCallsStateOk; rw [forall_snoc]; exact ⟨hUserState, trivial⟩
  -- 26. OpenOk
  · refine ⟨?_, ?_⟩
    · intro i t c hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_user x m t c)
      obtain ⟨ha, hb, hc⟩ := hOpen.1 i t c hi'
      refine ⟨?_, ?_, hc⟩
      · intro l hl
        obtain ⟨hnl, hs, hr⟩ := ha l hl
        refine ⟨hnl, ?_, ?_⟩
        · intro s n hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hs s n hmem
          · simp only [List.mem_singleton] at hmem
            exact absurd hmem.symm (rx_ne_sent x m s n)
        · intro rx0 m0 hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hr rx0 m0 hmem
          · simp only [List.mem_singleton, Entry.received.injEq] at hmem
            obtain ⟨rfl, rfl⟩ := hmem
            exact hlocal.trans hnl
      · intro b r hc0 hb0 hrem j s n hij hj hsyn hnosyn
        obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (rx_ne_sent x m s n)
        have hnosyn' : ∀ k, i < k → k < j → ∀ y o, tr[k]? = some (.sent y o) →
            y.seg.header.flags.syn = false := by
          intro k hk1 hk2 y o hk
          exact hnosyn k hk1 hk2 y o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        obtain ⟨k, s', addr, hk1, hk2, hk, haddr⟩ := hb b r hc0 hb0 hrem j s n hij hj' hsyn hnosyn'
        exact ⟨k, s', addr, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
          fun n' hn => haddr n' (by rw [getElem?_snoc_lt hltj] at hn; exact hn)⟩
    · intro i t c err hi l b r hc0 hinv j s n hij hj hsyn
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (rx_ne_sent x m s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      obtain ⟨k, t', l', b', r', hkj, hk⟩ := hOpen.2 i t c err hi l b r hc0 hinv j s n hij hj' hsyn
      exact ⟨k, t', l', b', r', hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  -- 27. PushOk
  · unfold PushOk; intro hpf; rw [forall_snoc]; exact ⟨hPush hpf, trivial⟩
  -- 28. IcmpOk
  · obtain ⟨hIcmp, hPmtu⟩ := hIcmp
    refine ⟨?_, hPmtu.append_neutral [e]
      (fun i ts ic => by cases i <;> simp [rx_ne_icmp x m])
      (fun i ts limit => by cases i <;> simp [rx_ne_wire x m])⟩
    refine ⟨?_, ?_⟩
    · intro i t c hi
      obtain ⟨_, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_report x m t _)
      exact hIcmp.1 i t c hi'
    · intro i t ic hi _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_icmp x m t ic)
      refine ⟨?_, ?_⟩
      · intro hsoft hfl hrep
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hfl hrep
        have hi1 := hnp4 i t ic hi' hsoft hfl hrep
        obtain ⟨t', ht'⟩ := (hIcmp.2 i t ic hi' hi1).1 hsoft hfl hrep
        exact ⟨t', by rw [getElem?_snoc_lt hi1]; exact ht'⟩
      · intro hsoft k hik hmid
        by_cases hltk : k < tr.length
        · have hi1 : i + 1 < tr.length := by omega
          have hmid' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := by
            intro j hj1 hj2
            obtain ⟨t', r, hj⟩ := hmid j hj1 hj2
            rw [getElem?_snoc_lt (by omega)] at hj
            exact ⟨t', r, hj⟩
          obtain ⟨hs1, hs2⟩ := (hIcmp.2 i t ic hi' hi1).2 hsoft k hik hmid'
          refine ⟨?_, ?_⟩
          · intro s n hk hrst
            rw [getElem?_snoc_lt hltk] at hk
            rw [take_snoc_of_le (Nat.le_of_lt hltk)]
            exact hs1 s n hk hrst
          · intro t' hk
            rw [getElem?_snoc_lt hltk] at hk
            exact hs2 t' hk
        · by_cases heqk : k = tr.length
          · subst heqk
            refine ⟨fun s n hk _ => by simp at hk, fun t' hk => by simp at hk⟩
          · have hge : (tr ++ [e]).length ≤ k := by simp; omega
            refine ⟨fun s n hk _ => (by rw [List.getElem?_eq_none hge] at hk; cases hk),
              fun t' hk => (by rw [List.getElem?_eq_none hge] at hk; cases hk)⟩
  -- 29. IpFieldsOk
  · unfold IpFieldsOk; rw [forall_snoc]; exact ⟨hIpFields, trivial⟩
  -- 30. LossRecoveryOk
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t y hi _ hep
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_loss x m t y)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hep ⊢
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hnp7 i t y hi' hep
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · exact recoveryRoundOk_snoc_nonSend hLossRec.2.1 (rx_ne_sent x m)
    · intro i rx0 m0 hi hrep hre
      by_cases hlti : i < tr.length
      · rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
        obtain ⟨k, t, c, hik, hkre, hk, hc⟩ := hnp8 i rx0 m0 hi hrep
        have hre_le := reactionEnd_le_length tr i hlti
        exact ⟨k, t, c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
          by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
      · by_cases heqi : i = tr.length
        · subst heqi
          rw [reactionEnd_snoc_at_end, List.length_append, List.length_singleton] at hre
          omega
        · have : (tr ++ [e]).length ≤ i := by simp; omega
          rw [List.getElem?_eq_none this] at hi; cases hi
    · intro i rx0 m0 hi hrep k t c hrek hk hcub hmid pc hpc
      obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (rx_ne_cong x m t c)
      have hlti : i < tr.length := by
        have := reactionEnd_gt (tr ++ [Entry.received x m]) i
        omega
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
      exact hLossRec.2.2.2.1 i rx0 m0 hi hrep k t c hrek hk' hcub hmid' pc hpc
    · intro i j s n rx0 m0 hi hrep i' hii' hi'j hi' hss x' m' hj hocc
      dsimp only
      intro hmid
      by_cases hltj : j < tr.length
      · rw [getElem?_snoc_lt hltj] at hj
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
          (hLossRec.2.2.2.2.1 i j s n rx0 m0 hi hrep i' hii' hi'j hi' hss x' m' hj hocc hmid')
        congr 1
        apply List.map_congr_left
        intro k hk
        rw [List.mem_filter] at hk
        have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
        rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
      · by_cases heqj : j = tr.length
        · subst heqj
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq, Entry.received.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          have hlti : i < tr.length := by omega
          rw [getElem?_snoc_lt hlti] at hi
          rw [getElem?_snoc_lt hi'j] at hi'
          rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
          rw [take_snoc_of_le (Nat.le_of_lt hi'j)] at hss
          rw [take_snoc_of_le (Nat.le_refl _), List.take_length] at hocc
          have htake_all : (tr ++ [e]).take (tr.length + 1) = tr ++ [e] := by
            rw [List.take_of_length_le (by simp)]
          rw [htake_all, proj_snoc_received] at hocc
          rw [reactionEnd_snoc_at_end] at hmid ⊢
          have hsub : tr.length + 1 - 1 = tr.length := by omega
          rw [hsub] at hmid ⊢
          have hmid' : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
              (match e' with
               | .lossDetected _ _ | .timerExpired _ => False
               | .congestion _ c' =>
                   reactionEnd tr i ≤ k →
                   ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
               | _ => True) := by
            intro k hk1 hk2 e' hk
            have hm := hmid k hk1 (Nat.le_of_lt hk2) e' (by rw [getElem?_snoc_lt hk2]; exact hk)
            cases e' with
            | congestion t' c' =>
              intro hle pc' hpc'
              exact hm (by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hle) pc'
                (by rw [take_snoc_of_le (Nat.le_of_lt hk2)]; exact hpc')
            | _ => exact hm
          rw [List.length_append, List.length_singleton]
          have hmax_eq : maxSmssInRange (tr ++ [Entry.received x m]) i' tr.length = maxSmssInRange tr i' (tr.length - 1) := by
            unfold maxSmssInRange
            rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
              List.filterMap_append]
            simp only [List.filter_cons, List.filter_nil, hi'j, Nat.le_refl, and_self, decide_true,
              ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
              List.append_nil]
            congr 1
            have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
                (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
              apply List.filter_congr
              intro k hk; rw [List.mem_range] at hk
              have h1 : k ≤ tr.length := Nat.le_of_lt hk
              have h2 : k ≤ tr.length - 1 := by omega
              simp [h1, h2]
            rw [hflt_eq]
            apply List.filterMap_congr
            intro k hk
            rw [List.mem_filter, List.mem_range] at hk
            rw [getElem?_snoc_lt hk.1]
          rw [hmax_eq]
          refine Nat.le_trans (Nat.le_of_eq ?_)
            (hloss_rec5_new i s n rx0 m0 hlti hi hrep i' hii' hi'j hi' hss hocc hmid')
          rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
          simp only [List.filter_cons, List.filter_nil, hi'j, Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Nat.add_zero]
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i' < k)) := by
            apply List.filter_congr
            intro k hk; rw [List.mem_range] at hk
            simp [Nat.le_of_lt hk]
          rw [hflt_eq]
          congr 1
          apply List.map_congr_left
          intro k hk
          rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
          rfl
        · have : (tr ++ [e]).length ≤ j := by simp; omega
          rw [List.getElem?_eq_none this] at hj; cases hj
    · intro i t y hi _
      dsimp only
      intro hcond
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_loss x m t y)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcond ⊢
      obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := hnp9 i t y hi' hcond
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hpc, hcw, hss, hcw2, hss2⟩
    · intro i s n ep r hi hss hep hmin
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_sent x m s n)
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
  -- 31. LocalAddressOk
  · intro i j s n hij hj
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (rx_ne_sent x m s n)
    have hlti : i < tr.length := by omega
    obtain ⟨hs, hr⟩ := hLocalAddr i j s n hij hj'
    exact ⟨fun y o hi => hs y o (by rw [getElem?_snoc_lt hlti] at hi; exact hi),
      fun y o hi => hr y o (by rw [getElem?_snoc_lt hlti] at hi; exact hi)⟩
  -- 32. ReturnRouteFromOptionOk
  · intro rx0 m0 hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hRetRoute rx0 m0 hmem
    · simp only [List.mem_singleton, Entry.received.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact hretRoute
  -- 33. SendDataOk
  · unfold SendDataOk; rw [forall_snoc]; exact ⟨hSendData, trivial⟩
  -- 34. SendAfterCloseOk
  · unfold SendAfterCloseOk; rw [forall_snoc]; exact ⟨hSendAfterClose, trivial⟩
  -- 35. FinAfterCloseOk
  · unfold FinAfterCloseOk; rw [forall_snoc]; exact ⟨hFinAfterClose, trivial⟩
  -- 36. AbortCallOk
  · unfold AbortCallOk; rw [forall_snoc]
    exact ⟨hAbortCall, fun hab => absurd hab (by rw [hno_abort]; decide)⟩
  -- 37. ReceiveDataOk
  · unfold ReceiveDataOk; rw [forall_snoc]; exact ⟨hRecvData, trivial⟩
  -- 38. AbortCloseOk (vacuous because ended (proj tr) = false!)
  · intro i t hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_wire x m _)
    have hmem_tr : Entry.wire (.closed t .abort) ∈ tr := List.mem_of_getElem? hi'
    have hmem_p : Event.closed t .abort ∈ proj tr := by
      unfold proj
      rw [List.mem_filterMap]
      exact ⟨.wire (.closed t .abort), hmem_tr, rfl⟩
    exact absurd hmem_p (not_mem_closed_of_ended_false hend t .abort)
  -- 39. RefusedOk
  · unfold RefusedOk; rw [forall_snoc]; exact ⟨hRefused, trivial⟩
  -- 40. CloseCallOk
  · refine ⟨?_, ?_⟩
    · intro i t hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_wire x m _)
      obtain ⟨j, t', hij, hj, hlive⟩ := hCloseCall.1 i t hi'
      exact ⟨j, t', hij, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlive⟩
    · intro i t hi hlive hph
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_user x m t .close)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hlive hph ⊢
      obtain ⟨hi1, hi2⟩ := hnp5 i t hi' hlive hph
      obtain ⟨ha, hb⟩ := hCloseCall.2 i t hi' hlive hph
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
  -- 41. LossDetectedOk
  · unfold LossDetectedOk; rw [forall_snoc]; exact ⟨hLossDet, trivial⟩
  -- 42. SynRequiresOpenOk
  · unfold SynRequiresOpenOk; rw [forall_snoc]; exact ⟨hSynReq, hsyn_req⟩
  -- 43. UserTimeoutOk
  · refine ⟨?_, ?_⟩
    · intro i t hi hexp
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_timer x m t)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      have hi2 := hnp11 i t hi' hexp
      obtain ⟨ha, hb⟩ := hUserTimeout.1 i t hi' hexp
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · obtain ⟨k, t', hresp, hk, hnos⟩ := ha (by omega)
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk, fun j hj1 hj2 s n hj => ?_⟩
        rw [getElem?_snoc_lt (by omega)] at hj
        exact hnos j hj1 hj2 s n hj
      · obtain ⟨k, t', hresp, hk⟩ := hb hi2
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
    · intro i t hi hexp _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_wire x m _)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      obtain ⟨k, t', hk, hresp⟩ := hnp12 i t hi' hexp
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
      rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
      · exact Or.inl (by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hri)
      · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
          by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hr1,
          by rw [inResponse_snoc_of_le tr e j k (Nat.le_of_lt hltk)]; exact hr2⟩
  -- 44. ReportSoundOk
  · intro i t r hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rx_ne_report x m t r)
    have hsound := hRepSound i t r hi'
    cases r with
    | closedNormally =>
      obtain ⟨j, tc, c, hresp, hj, hc⟩ := hsound
      have hji := lt_of_inResponse hresp
      exact ⟨j, tc, c, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj, hc⟩
    | aborted =>
      rcases hsound with ⟨j, rx0, m0, hresp, hj, hact⟩ | ⟨j, tc, hresp, hj⟩ | ⟨j, tc, hresp, hj⟩ |
        ⟨j, tu, hresp, hj⟩ | ⟨j, trc, hresp, hj⟩
      · have hji := lt_of_inResponse hresp
        exact Or.inl ⟨j, rx0, m0, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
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
      obtain ⟨j, rx0, m0, hji, hire, hj, hact, hest, hfin, uOff, hu, hlt, hup, hn⟩ := hsound
      exact ⟨j, rx0, m0, hji, by rw [reactionEnd_snoc_nonReaction tr e j (by omega) hnr]; exact hire,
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
  -- 45. TimestampOfferOk
  · exact timestampOfferOk_snoc (fun s n isSent => (rx_ne_sent x m s n isSent).elim)
      (fun _ _ observed htw => by
        cases observed
        exact htsTw htw) hTsOffer
  · apply hChallenge.snoc
    intro received more same
    cases same
    exact hchallenge
  · exact hIsn.snoc_nonSend (rx_ne_sent x m)

/-- Count prior challenge decisions at or after the native window start. -/
def challengeCountSince {M : Type} (lcfg : LocalConfig) (a : Agreed)
    (tr : List (Entry M)) (start : Nat) : Nat :=
  ((List.range tr.length).filter fun j =>
    match (tr[j]? : Option (Entry M)) with
    | some (.received y _) => challengeAnswered lcfg a (proj (tr.take j)) y && decide (start ≤ y.t)
    | _ => false).length

/-- The new trace entry contributes one exactly when it is a challenge reply
in the same window. -/
theorem challengeCountSince_snoc {M : Type} (lcfg : LocalConfig) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M) (start : Nat) :
    challengeCountSince lcfg a (tr ++ [e]) start =
      challengeCountSince lcfg a tr start +
        match e with
        | .received y _ => if challengeAnswered lcfg a (proj tr) y && decide (start ≤ y.t) then 1 else 0
        | _ => 0 := by
  unfold challengeCountSince
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.length_append]
  congr 1
  · apply congrArg List.length
    apply List.filter_congr
    intro j member
    have earlier := List.mem_range.mp member
    rw [List.getElem?_append_left earlier, List.take_append_of_le_length (Nat.le_of_lt earlier)]
  · rw [List.filter_cons, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    cases e <;> simp
    split <;> rfl

/-- A selected challenge consumes one count and a discarded arrival can
leave the count unchanged. -/
theorem challengeCountSince_received_bound {M : Type} {lcfg : LocalConfig} {a : Agreed}
    {tr : List (Entry M)} {start used : Nat} (x : Rx) (m : RecvMore) (sent : Bool)
    (before : used ≤ challengeCountSince lcfg a tr start)
    (answered : sent = true →
      challengeAnswered lcfg a (proj tr) x = true ∧ start ≤ x.t) :
    used + (if sent then 1 else 0) ≤ challengeCountSince lcfg a (tr ++ [.received x m]) start := by
  rw [challengeCountSince_snoc]
  dsimp only
  cases sent
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact before.trans (Nat.le_add_right _ _)
  · obtain ⟨yes, timed⟩ := answered rfl
    simp only [yes, timed, decide_true, Bool.and_self, ↓reduceIte]
    exact Nat.add_le_add_right before 1

/-- The native fixed window only counts arrivals inside the current modeled
interval while its start has not expired. -/
theorem challengeCountSince_le_interval {M : Type} {lcfg : LocalConfig} {a : Agreed}
    {tr : List (Entry M)} {start now interval : Nat} (live : now < start + interval) :
    challengeCountSince lcfg a tr start ≤
      ((List.range tr.length).filter fun j =>
        match (tr[j]? : Option (Entry M)) with
        | some (.received y _) =>
          challengeAnswered lcfg a (proj (tr.take j)) y && decide (now < y.t + interval)
        | _ => false).length := by
  let since (j : Nat) : Bool :=
    match (tr[j]? : Option (Entry M)) with
    | some (.received y _) => challengeAnswered lcfg a (proj (tr.take j)) y && decide (start ≤ y.t)
    | _ => false
  let recent (j : Nat) : Bool :=
    match (tr[j]? : Option (Entry M)) with
    | some (.received y _) =>
      challengeAnswered lcfg a (proj (tr.take j)) y && decide (now < y.t + interval)
    | _ => false
  have subset : ∀ j, since j = true → recent j = true := by
    intro j counted
    unfold since recent at *
    cases seen : tr[j]? with
    | none => simp [seen] at counted
    | some e =>
        cases e <;> simp only [seen, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at counted ⊢
        exact ⟨counted.1, Nat.lt_of_lt_of_le live (Nat.add_le_add_right counted.2 _)⟩
  change ((List.range tr.length).filter since).length ≤ ((List.range tr.length).filter recent).length
  have eq : ((List.range tr.length).filter recent).filter since = (List.range tr.length).filter since := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro j _
    cases counted : since j
    · simp [counted]
    · simp [counted, subset j counted]
  rw [← eq]
  exact List.filter_sublist.length_le

/-- A native suppression with no host policy is justified by its live window
count. An expired native window can suppress only at a zero limit. -/
theorem challengeArrivalOk_of_window {M : Type} {lcfg : LocalConfig} {cfg : EndpointConfig}
    {a : Agreed} {tr : List (Entry M)} {x : Rx} {nativeCount start : Nat}
    (host : x.d.hostThrottled = false)
    (reason : x.d.throttled = true → challengeLimitNow cfg tr = 0 ∨
      (x.t < start + challengeIntervalNow cfg tr ∧
        challengeLimitNow cfg tr ≤ nativeCount ∧ nativeCount ≤ challengeCountSince lcfg a tr start)) :
    ChallengeArrivalOk lcfg cfg a tr x := by
  refine ⟨?_, ?_⟩
  · intro h
    rw [host] at h
    cases h
  · intro suppressed
    apply Or.inr
    rcases reason suppressed with zero | ⟨live, reached, count⟩
    · rw [zero]
      exact Nat.zero_le _
    · exact reached.trans (count.trans (challengeCountSince_le_interval live))

#print axioms validTraceUntimed_snoc_received
#print axioms endpointTraceUntimed_snoc_received
#print axioms challengeCountSince_snoc
#print axioms challengeArrivalOk_of_window

end TcpLayerTopDataRfcRx
