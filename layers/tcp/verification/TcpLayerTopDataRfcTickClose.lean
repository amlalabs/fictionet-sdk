import TcpLayerTopDataRfcTick
import TcpLayerTopRecoverable

/-! # Frozen RFC trace and host-log snoc preservation for `.wire (.closed t .timeout)` + report

Pure `TcpProtoSpec` / `HostForm` snoc preservation for closing a connection on
timeout (R2, user timeout, or keep-alive probe timeout):
* `endpointTraceUntimed_snoc_closed_timeout`: appends `.wire (.closed t .timeout)`
  after an open `.timerExpired t` at `tr.length - 1` (or directly), discharging
  `R2Ok.2` and `UserTimeoutOk.1.1` via `inResponse_next`.
* `endpointTraceUntimed_and_noPending_snoc_closed_timeout_report`: appends
  `[.wire (.closed t .timeout), .report t rep]` (`rep = .aborted` or `.userTimeout`),
  preserving `EndpointTraceUntimed` and restoring full `NoPendingEndpointObligations`.
* `hostReads_snoc_conn_closed_timeout`: lifts `HostReads` across `.wire (.closed t .timeout)`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataRfcLoss TcpLayerTopDataRfcTick TcpLayerTopRecoverable

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcTickClose

variable {Message : Type}

/-! ## `EndpointTraceUntimed` snoc preservation for `.wire (.closed t .timeout)` -/

private theorem ct_ne_sent (t : Nat) (s : Tx) (n : SendMore) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .sent s n := by intro h; cases h
private theorem ct_ne_received (t : Nat) (x : Rx) (m : RecvMore) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .received x m := by intro h; cases h
private theorem ct_ne_rtt (t t' r : Nat) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .rtt t' r := by intro h; cases h
private theorem ct_ne_timer (t t' : Nat) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .timerExpired t' := by intro h; cases h
private theorem ct_ne_cong (t t' : Nat) (c : CongestionVars) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .congestion t' c := by intro h; cases h
private theorem ct_ne_report (t t' : Nat) (r : Report) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .report t' r := by intro h; cases h
private theorem ct_ne_icmp (t t' : Nat) (ic : IcmpError Message) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .icmp t' ic := by intro h; cases h
private theorem ct_ne_user (t t' : Nat) (c : UserCall) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .user t' c := by intro h; cases h
private theorem ct_ne_loss (t t' : Nat) (y : UInt32) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .lossDetected t' y := by intro h; cases h
private theorem ct_ne_cwnd (t t' : Nat) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .wire (.cwndReduced t') := by intro h; cases h
private theorem ct_ne_abort (t t' : Nat) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .wire (.closed t' .abort) := by intro h; cases h
private theorem ct_ne_userClose (t t' : Nat) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .wire (.closed t' .userClose) := by intro h; cases h
private theorem ct_ne_normal (t t' : Nat) (c : CloseCause) (hc : c = .finished ∨ c = .timeWaitDone) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .wire (.closed t' c) := by
  rcases hc with rfl | rfl <;> intro h <;> cases h

/-- Appending `.wire (.closed t .timeout)` to a trace `tr` (which may have an
unclosed `.timerExpired` at `tr.length - 1`!) preserves all 44 conjuncts of
`EndpointTraceUntimed`, discharging `R2Ok.2` and `UserTimeoutOk.1.1` at
`i = tr.length - 1` via `inResponse_next`. -/
theorem endpointTraceUntimed_snoc_closed_timeout {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno_abort : tr.any Entry.abortCall = false)
    (htime : ∀ x ∈ tr, x.time ≤ t)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.wire (.closed t .timeout)])))
    -- Non-timerExpired pending obligations on `tr`:
    (hnp1 : ∀ i x m, tr[i]? = some (.received x m) → x.d.action = .reset → i + 1 < tr.length)
    (hnp2 : ∀ i t0 c, tr[i]? = some (.wire (.closed t0 c)) → (c = .finished ∨ c = .timeWaitDone) → i + 1 < tr.length)
    (hnp3 : ∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
      let p := proj (tr.take i)
      established a (p ++ [.received x]) = true → (peerFinSeq a p).isNone = true →
      ∀ uOff, rxUrgentOffset a p x = some uOff → (receivedStream (tr.take i)).length < uOff →
      (match rcvUpOffset a p with
       | none => true
       | some v => decide (v ≤ (receivedStream (tr.take i)).length) || decide (v < uOff)) = true →
      ∃ k t' n, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.report t' (.urgent n)) ∧
        n = uOff - (receivedStream (tr.take i)).length)
    (hnp4 : ∀ i t0 ic, tr[i]? = some (.icmp t0 ic) → ic.soft = true →
      ic.seqInFlight a (proj (tr.take i)) = true → reportsOn cfg (tr.take i) = true → i + 1 < tr.length)
    (hnp5 : ∀ i t0, tr[i]? = some (.user t0 .close) →
      connectionLive a (tr.take i) reopened = true →
      (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
      i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length))
    (hnp6_lt : ∀ i t0, i + 1 < tr.length → tr[i]? = some (.timerExpired t0) →
      ∀ y, earliestOutstanding a (proj (tr.take i)) = some y →
      ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 → reached a (tr.take i) y t0 r2 = true →
      probesAnswered a (proj (tr.take i)) = false → i + 1 < tr.length)
    (hnp7 : ∀ i t0 y, tr[i]? = some (.lossDetected t0 y) →
      (lossEpisode a (tr.take i)).1 = none →
      ∃ k t' c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t' c) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss)
    (hnp8 : ∀ i x m, tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
      ∃ k t' c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t' c) ∧ c.cwnd ≤ c.ssthresh)
    (hnp9 : ∀ i t0 y, tr[i]? = some (.lossDetected t0 y) →
      let p := proj (tr.take i)
      let ep := lossEpisode a (tr.take i)
      ((ep.1.isSome ∧ 1 < sendCount a p y) ∨
        (ep.1.isNone ∧ ∃ w, ep.2 = some w ∧ le32 w.start y = true ∧ lt32 y w.windowEnd = true)) →
      ∃ k t' c pc, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t' c) ∧
        congestionNow (tr.take i) = some pc ∧
        (c.cwnd < pc.cwnd ∨ pc.cwnd ≤ c.smss) ∧ (c.ssthresh < pc.ssthresh ∨ pc.ssthresh ≤ 2 * c.smss) ∧
        c.cwnd ≤ (if cubicOn (tr.take i) then c.ssthresh else max (pc.cwnd / 2) c.smss) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a p) c.smss)
    (hnp10 : ∀ i j s n x m, i < j → tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
      streamSend a (proj (tr.take i)) s.seg = true → sentOnce a (tr.take j) i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr.take j))) y = true ∧
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
      ∃ k, i < k ∧ k < reactionEnd tr j ∧ ∃ t' r, tr[k]? = some (.rtt t' r))
    (hnp11_lt : ∀ i t0, i + 1 < tr.length → tr[i]? = some (.timerExpired t0) →
      userTimeoutExpiredAt a (tr.take i) t0 = true → i + 2 < tr.length)
    (hnp12 : ∀ i t0, tr[i]? = some (.wire (.closed t0 .timeout)) →
      userTimeoutExpiredAt a (tr.take i) t0 = true →
      ∃ k t', tr[k]? = some (.report t' .userTimeout) ∧
        (inResponse tr i k = true ∨
          ∃ j te, j < i ∧ tr[j]? = some (.timerExpired te) ∧
            inResponse tr j i = true ∧ inResponse tr j k = true))
    -- New `TimeoutCloseOk` justification at `i = tr.length`:
    (hTimeoutClose_new :
      let p := proj tr
      (∃ j te y r2, inResponse (tr ++ [.wire (.closed t .timeout)]) j tr.length = true ∧
        tr[j]? = some (.timerExpired te) ∧
        let q := tr.take (j + 1)
        probesAnswered a (proj q) = false ∧ earliestOutstanding a (proj q) = some y ∧
          (thresholds cfg a q y).2 = some r2 ∧ reached a q y te r2 = true ∧
          (awaitingSynAck a (proj q) = true → ∀ f, (transmissions a q y).2 = some f → f + 180000 ≤ t)) ∨
      (probesAnswered a p = false ∧
        ∃ ms y f, userTimeoutNow tr = some ms ∧ earliestOutstanding a p = some y ∧
          stalledSince a tr y = some f ∧ f + ms ≤ t) ∨
      (earliestOutstanding a p = none ∧ (keepAliveNow cfg tr).1 = true ∧
        2 ≤ keepAlivesUnanswered a p ∧
        ∀ tk, lastKeepAliveTime a p = some tk →
          (tk : Rat) + (rtoAfter cfg.rto a tr).rto ≤ (t : Rat))) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t .timeout)]) reopened := by
  let e : Entry Message := .wire (.closed t .timeout)
  have hnr : e.isReaction = false := rfl
  have htxs_eq : txs (proj (tr ++ [e])) = txs (proj tr) := by
    rw [proj_append]; simp [e, proj, Entry.event?, txs_append, txs, Event.tx?]
  have hrxs_eq : rxs (proj (tr ++ [e])) = rxs (proj tr) := by
    rw [proj_append]; simp [e, proj, Entry.event?, rxs_append, rxs, Event.rx?]
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsNew, _,
     hRttClear, hRetrans, hTimeoutResend, hRttSamples, hRttPerRtt,
     hR1, hR2, hTimeoutClose, hKeepAlive,
     hCongRec, hCaPerRtt, hCwndBound, hEceTimer, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWndUpd,
     hUserState, hOpen, hPush, hIcmp, hIpFields, hLossRec, hLocalAddr, hRetRoute,
     hSendData, hSendAfterClose, hFinAfterClose, hAbortCall, hRecvData,
     hAbortClose, hRefused, hCloseCall, hLossDet, hSynReq, hUserTimeout, hRepSound⟩
  refine ⟨?_, ?_, hCfgV, hTsNew, hvalid',
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. ShapeOk
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hShape x hx
    · simp only [List.mem_singleton] at hx; subst hx; trivial
  -- 2. EntryTimesOk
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
  -- 6. RttClearOk
  · unfold RttClearOk; rw [forall_snoc]; exact ⟨hRttClear, trivial⟩
  -- 7. RetransmitTimingOk
  · unfold RetransmitTimingOk; rw [forall_snoc]; exact ⟨hRetrans, trivial⟩
  -- 8. TimeoutResendOk
  · intro i j t0 hij hi hout
    dsimp only
    intro x m hj hsack hmid hltuna hdata hret z hz
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_sent t x m)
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
  -- 9. RttSamplesOk
  · intro k t0 r hk
    obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (ct_ne_rtt t t0 r)
    obtain ⟨j, x, m, hjk, htrig, hno, hacks, hbranch⟩ := hRttSamples k t0 r hk'
    refine ⟨j, x, m, hjk,
      by rw [take_snoc_of_le (Nat.le_of_lt hltk)]; exact htrig,
      by rw [take_snoc_of_le (Nat.le_of_lt hltk)]; exact hno,
      by rw [take_snoc_of_le (by omega)]; exact hacks, ?_⟩
    rcases hbranch with ⟨i, s, n, hij, hi, hss, hocc, hdt, hok⟩ | ⟨hts, i, s, n, hij, hi, hdt, htsm⟩
    · exact Or.inl ⟨i, s, n, hij,
        by rw [getElem?_snoc_lt (by omega)]; exact hi,
        by rw [take_snoc_of_le (by omega)]; exact hss,
        by rw [take_snoc_of_le (by omega)]; exact hocc, hdt,
        by rw [take_snoc_of_le (by omega)]; exact hok⟩
    · exact Or.inr ⟨by rw [take_snoc_of_le (by omega)]; exact hts,
        i, s, n, hij, by rw [getElem?_snoc_lt (by omega)]; exact hi, hdt, htsm⟩
  -- 10. RttPerRttOk
  · intro i j s n x m hij _ hi hj hss hso hocc _
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_received t x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso
    obtain ⟨k, hik, hkre, t', r, hk⟩ := hnp10 i j s n x m hij hi hj' hss hso hocc
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr e j hltj hnr]; exact hkre,
      t', r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  -- 11. R1Ok
  · intro i j x m z n y0 hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_sent t z n)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss1
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss2 hreach hpa ⊢
    have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
        streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y0 = false := by
      intro k hk1 hk2 w o hk hssk
      exact hmid k hk1 hk2 w o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        (by rw [take_snoc_of_le (by omega)]; exact hssk)
    obtain ⟨⟨k1, t1, hk1a, hk1b, hk1⟩, hrep⟩ :=
      hR1 i j x m z n y0 hij hi hj' hss1 hocc1 hss2 hocc2 hreach hpa hmid'
    refine ⟨⟨k1, t1, hk1a, hk1b, by rw [getElem?_snoc_lt (by omega)]; exact hk1⟩, fun hron => ?_⟩
    obtain ⟨k2, t2, hk2a, hk2b, hk2⟩ := hrep hron
    have hltk2 : k2 < tr.length := Nat.lt_trans hk2a.1 hltj
    have hss_snoc : sameStall a (tr ++ [e]) y0 k2 j := by
      obtain ⟨hk2j, h1, h2⟩ := hk2a
      refine ⟨hk2j, fun l hl1 hl2 => ?_, fun l r m' hl1 hl2 hl hack hact => ?_⟩
      · rw [take_snoc_of_le (by omega), take_snoc_of_le (Nat.le_of_lt hltj)]
        exact h1 l hl1 hl2
      · rw [getElem?_snoc_lt (by omega)] at hl
        rw [take_snoc_of_le (by omega), take_snoc_of_le (by omega)]
        exact h2 l r m' hl1 hl2 hl hack hact
    exact ⟨k2, t2, hss_snoc, by rw [take_snoc_of_le (Nat.le_of_lt hltk2)]; exact hk2b,
      by rw [getElem?_snoc_lt hltk2]; exact hk2⟩
  -- 12. R2Ok (at i + 1 = tr.length, k = tr.length discharges R2Ok.2 via inResponse_next!)
  · refine ⟨?_, ?_⟩
    · intro j z n hj hss y0 hocc hout r2 hr2
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_sent t z n)
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss hout hr2 ⊢
      exact hR2.1 j z n hj' hss y0 hocc hout r2 hr2
    · intro i t0 hi _ y0 hy r2 hr2 hreach hpa
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_timer t t0)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hy hr2 hreach hpa
      by_cases hi1 : i + 1 < tr.length
      · have hi1' := hnp6_lt i t0 hi1 hi' y0 hy r2 hr2 hreach hpa
        obtain ⟨k, t', hresp, hk⟩ := hR2.2 i t0 hi' hi1' y0 hy r2 hr2 hreach hpa
        have hltk : k < tr.length := by
          rcases hk with hk | ⟨_, _, hk⟩ <;> exact (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp, ?_⟩
        rcases hk with hk | ⟨hp, hpo, hk⟩
        · exact Or.inl (by rw [getElem?_snoc_lt hltk]; exact hk)
        · exact Or.inr ⟨by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hp,
            by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hpo,
            by rw [getElem?_snoc_lt hltk]; exact hk⟩
      · have heq : tr.length = i + 1 := by omega
        refine ⟨tr.length, t, ?_, Or.inl (by simp [e])⟩
        rw [heq]; exact inResponse_next (tr ++ [e]) i
  -- 13. TimeoutCloseOk (at i = tr.length, hTimeoutClose_new!)
  · intro i t0 cause hcause hi
    by_cases hlti : i < tr.length
    · rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)]
      rcases hTimeoutClose i t0 cause hcause hi with ⟨j, te, y0, r2, hresp, hj, hrest⟩ | h2 | h3
      · have hji := lt_of_inResponse hresp
        exact Or.inl ⟨j, te, y0, r2,
          by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj,
          by rw [take_snoc_of_le (by omega)]; exact hrest⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · by_cases heqi : i = tr.length
      · subst heqi
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hi
        obtain ⟨rfl, rfl⟩ : t = t0 ∧ CloseCause.timeout = cause := by cases hi; exact ⟨rfl, rfl⟩
        rw [take_snoc_of_le (Nat.le_refl _), List.take_length]
        rcases hTimeoutClose_new with ⟨j, te, y0, r2, hresp, hj, hrest⟩ | h2 | h3
        · have hjlt : j < tr.length := lt_of_inResponse hresp
          exact Or.inl ⟨j, te, y0, r2, hresp,
            by rw [getElem?_snoc_lt hjlt]; exact hj,
            by rw [take_snoc_of_le (by omega)]; exact hrest⟩
        · exact Or.inr (Or.inl ⟨rfl, h2⟩)
        · exact Or.inr (Or.inr ⟨rfl, h3⟩)
      · have : (tr ++ [e]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  -- 14. KeepAliveOk
  · unfold KeepAliveOk; rw [forall_snoc]; exact ⟨hKeepAlive, trivial⟩
  -- 15. CongestionRecordsOk
  · unfold CongestionRecordsOk; refine ⟨?_, ?_, ?_⟩
    · rw [forall_snoc]; exact ⟨hCongRec.1, trivial⟩
    · intro i t0 hi hest hcn hout j x m hij hj hss hdata
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_sent t x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hcn hout ⊢
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
      obtain ⟨k, t', c, hk1, hk2, hk, hcw, hss2⟩ :=
        hCongRec.2.1 i t0 hi hest hcn hout j x m hij hj' hss hdata
      exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hcw, hss2⟩
    · intro i x m hi hacks hrec hep pc hpc j s n hij hj hss hdata
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_sent t s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hacks hrec hep hpc
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
      obtain ⟨k, t', c, hk1, hk2, hk, hcw⟩ :=
        hCongRec.2.2 i x m hi hacks hrec hep pc hpc j s n hij hj' hss hdata
      exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hcw⟩
  -- 16. CaPerRttOk
  · intro i j s n x m hij hi hj hss hocc
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_received t x m)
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
  -- 17. CwndBoundOk
  · unfold CwndBoundOk; rw [forall_snoc]; exact ⟨hCwndBound, trivial⟩
  -- 18. EceTimerOk
  · refine ⟨?_, ?_⟩
    · intro i x m hi hact hece hecn hred c hcn hcw j s n hij hj hnew
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_sent t s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew
      obtain ⟨k, t', hk1, hk2, hk, hdt⟩ :=
        hEceTimer.1 i x m hi hact hece hecn hred c hcn hcw j s n hij hj' hnew
      have hre_le := reactionEnd_le_length tr i hlti
      refine ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, ?_⟩
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_nonReaction tr e i hlti hnr, take_snoc_of_le hre_le]
      exact hdt
    · intro i x m hi hact hece hecn hred c hcn hcw k t0 hik hk hno
      obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (ct_ne_timer t t0)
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
  -- 19. EcnResponseOk
  · intro i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hdata
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_sent t s n)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hcn hred ⊢
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
    obtain ⟨k, t', c, hk1, hk2, hk, hss2, hcw2⟩ :=
      hEcnResp i x m pc hi hact hece hest hecn hcn hred j s n hij hj' hss hdata
    exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hss2, hcw2⟩
  -- 20. CwndReducedOk
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t0 c pc hi hcn hltcw hndef hect j x m hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_sent t x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcn hndef hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ :=
        hCwndRed.1 i t0 c pc hi hcn hltcw hndef hect j x m hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t0 hi hest hect j x m hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_sent t x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ :=
        hCwndRed.2.1 i t0 hi hest hect j x m hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_sent t s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hect hcn hred
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ :=
        hCwndRed.2.2.1 i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t0 hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_cwnd t t0)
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
  -- 21. CloseReportOk
  · intro i _
    refine ⟨?_, ?_⟩
    · intro x m hi hact
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_received t x m)
      have hi1 := hnp1 i x m hi' hact
      obtain ⟨k, t', hresp, hk⟩ := (hCloseRep i hi1).1 x m hi' hact
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
        by rw [getElem?_snoc_lt hltk, take_snoc_of_le (by omega)]; exact hk⟩
    · intro t0 c hi hc
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_normal t t0 c hc)
      have hi1 := hnp2 i t0 c hi' hc
      obtain ⟨k, t', hresp, hk⟩ := (hCloseRep i hi1).2 t0 c hi' hc
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
        by rw [getElem?_snoc_lt hltk]; exact hk⟩
  -- 22. UrgentReportOk
  · intro i x m hi _ hact
    dsimp only
    intro hest hfin uOff hu hu_lt hup
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_received t x m)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hfin hu hu_lt hup ⊢
    obtain ⟨k, t', n, hik, hkre, hk, hn⟩ := hnp3 i x m hi' hact hest hfin uOff hu hu_lt hup
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', n, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
  -- 23. SendUrgentOk
  · unfold SendUrgentOk; rw [forall_snoc]; exact ⟨hSendUrg, trivial⟩
  -- 24. WindowUpdateBackedOk
  · intro i x m hi
    dsimp only
    intro hba hwu hall j t0 n hji hj hack hnsyn hnrst hmid
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_sent t x m)
    rw [getElem?_snoc_lt (by omega)] at hj
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hba hwu hall ⊢
    rw [take_snoc_of_le (by omega)]
    have hmid' : ∀ k, j < k → k < i → ∀ w o, tr[k]? = some (.sent w o) →
        !(w.seg.header.flags.ack && !w.seg.header.flags.syn && !w.seg.header.flags.rst) := by
      intro k hk1 hk2 w o hk
      exact hmid k hk1 hk2 w o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
    exact hWndUpd i x m hi' hba hwu hall j t0 n hji hj hack hnsyn hnrst hmid'
  -- 25. UserCallsStateOk
  · unfold UserCallsStateOk; rw [forall_snoc]; exact ⟨hUserState, trivial⟩
  -- 26. OpenOk
  · refine ⟨?_, ?_⟩
    · intro i t0 c hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_user t t0 c)
      obtain ⟨ha, hb, hc⟩ := hOpen.1 i t0 c hi'
      refine ⟨?_, ?_, hc⟩
      · intro l hl
        obtain ⟨hnl, hs, hr⟩ := ha l hl
        refine ⟨hnl, ?_, ?_⟩
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hs x m hmem
          · simp only [List.mem_singleton] at hmem; exact absurd hmem.symm (ct_ne_sent t x m)
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hr x m hmem
          · simp only [List.mem_singleton] at hmem; exact absurd hmem.symm (ct_ne_received t x m)
      · intro b r hc0 hb0 hrem j x m hij hj hsyn hnosyn
        obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_sent t x m)
        have hnosyn' : ∀ k, i < k → k < j → ∀ w n, tr[k]? = some (.sent w n) →
            w.seg.header.flags.syn = false := by
          intro k hk1 hk2 w n hk
          exact hnosyn k hk1 hk2 w n (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        obtain ⟨k, s, addr, hk1, hk2, hk, haddr⟩ := hb b r hc0 hb0 hrem j x m hij hj' hsyn hnosyn'
        exact ⟨k, s, addr, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
          fun n hn => haddr n (by rw [getElem?_snoc_lt hltj] at hn; exact hn)⟩
    · intro i t0 c err hi l b r hc0 hinv j x m hij hj hsyn
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_sent t x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      obtain ⟨k, t', l', b', r', hkj, hk⟩ := hOpen.2 i t0 c err hi l b r hc0 hinv j x m hij hj' hsyn
      exact ⟨k, t', l', b', r', hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  -- 27. PushOk
  · unfold PushOk; intro hpf; rw [forall_snoc]; exact ⟨hPush hpf, trivial⟩
  -- 28. IcmpOk
  · refine ⟨?_, ?_⟩
    · intro i t0 c hi
      obtain ⟨_, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_report t t0 _)
      exact hIcmp.1 i t0 c hi'
    · intro i t0 ic hi _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_icmp t t0 ic)
      refine ⟨?_, ?_⟩
      · intro hsoft hfl hrep
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hfl hrep
        have hi1 := hnp4 i t0 ic hi' hsoft hfl hrep
        obtain ⟨t', ht'⟩ := (hIcmp.2 i t0 ic hi' hi1).1 hsoft hfl hrep
        exact ⟨t', by rw [getElem?_snoc_lt hi1]; exact ht'⟩
      · intro hsoft k hik hmid
        refine ⟨fun x m hk hrst => ?_, fun t' hk => ?_⟩
        · obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (ct_ne_sent t x m)
          rw [take_snoc_of_le (Nat.le_of_lt hltk)]
          have hmid' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := by
            intro j hj1 hj2
            obtain ⟨t', r, hj⟩ := hmid j hj1 hj2
            rw [getElem?_snoc_lt (by omega)] at hj; exact ⟨t', r, hj⟩
          exact ((hIcmp.2 i t0 ic hi' (by omega)).2 hsoft k hik hmid').1 x m hk' hrst
        · obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (ct_ne_abort t t')
          have hmid' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := by
            intro j hj1 hj2
            obtain ⟨t', r, hj⟩ := hmid j hj1 hj2
            rw [getElem?_snoc_lt (by omega)] at hj; exact ⟨t', r, hj⟩
          exact ((hIcmp.2 i t0 ic hi' (by omega)).2 hsoft k hik hmid').2 t' hk'
  -- 29. IpFieldsOk
  · unfold IpFieldsOk; rw [forall_snoc]; exact ⟨hIpFields, trivial⟩
  -- 30. LossRecoveryOk
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t0 y0 hi _ hep
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_loss t t0 y0)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hep ⊢
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hnp7 i t0 y0 hi' hep
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · intro i j s n x m ep hij hi hj hss hep hocc
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_received t x m)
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
      rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk)]
    · intro i x m hi hrep _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_received t x m)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hnp8 i x m hi' hrep
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · intro i x m hi hrep k t0 c hrek hk hcub hmid pc hpc
      obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (ct_ne_cong t t0 c)
      have hlti : i < tr.length := by have := reactionEnd_gt (tr ++ [Entry.wire (.closed t .timeout)]) i; omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      rw [reactionEnd_snoc_nonReaction tr e i hlti hnr] at hrek
      rw [take_snoc_of_le (Nat.le_of_lt hltk)] at hcub hpc
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with
          | .lossDetected _ _ | .timerExpired _ => False
          | .congestion _ c' => reactionEnd tr i ≤ j → ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
          | _ => True) := by
        intro j hj1 hj2 e' hj
        have h1 := hmid j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
        cases e' with
        | congestion t1 c' =>
          intro hle pc' hpc'
          exact h1 (by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hle) pc'
            (by rw [take_snoc_of_le (by omega)]; exact hpc')
        | _ => exact h1
      exact hLossRec.2.2.2.1 i x m hi hrep k t0 c hrek hk' hcub hmid' pc hpc
    · intro i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hocc
      dsimp only
      intro hmid
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_received t x' m')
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
          | .congestion _ c' => reactionEnd tr i ≤ k → ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
          | _ => True) := by
        intro k hk1 hk2 e' hk
        have h1 := hmid k hk1 hk2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        cases e' with
        | congestion t1 c' =>
          intro hle pc' hpc'
          exact h1 (by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hle) pc'
            (by rw [take_snoc_of_le (by omega)]; exact hpc')
        | _ => exact h1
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
    · refine ⟨?_, ?_⟩
      · intro i t0 y0 hi _
        dsimp only
        intro hcond
        obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_loss t t0 y0)
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcond ⊢
        obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := hnp9 i t0 y0 hi' hcond
        have hre_le := reactionEnd_le_length tr i hlti
        exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
          by rw [getElem?_snoc_lt (by omega)]; exact hk, hpc, hcw, hss, hcw2, hss2⟩
      · intro i s n ep r hi hss hep hr
        obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_sent t s n)
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss hep hr
        rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
        simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        refine Nat.le_trans (Nat.le_of_eq ?_) (hLossRec.2.2.2.2.2.2 i s n ep r hi' hss hep hr)
        congr 1
        apply List.filter_congr; intro k hk; simp only [List.mem_range] at hk
        rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk)]
  -- 31. LocalAddressOk
  · intro i j x m hij hj
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ct_ne_sent t x m)
    have hlti : i < tr.length := by omega
    obtain ⟨hs, hr⟩ := hLocalAddr i j x m hij hj'
    exact ⟨fun w n hi => hs w n (by rw [getElem?_snoc_lt hlti] at hi; exact hi),
      fun w n hi => hr w n (by rw [getElem?_snoc_lt hlti] at hi; exact hi)⟩
  -- 32. ReturnRouteFromOptionOk
  · intro x m hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hRetRoute x m hmem
    · simp only [List.mem_singleton] at hmem; exact absurd hmem.symm (ct_ne_received t x m)
  -- 33–37. SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
  · unfold SendDataOk; rw [forall_snoc]; exact ⟨hSendData, trivial⟩
  · unfold SendAfterCloseOk; rw [forall_snoc]; exact ⟨hSendAfterClose, trivial⟩
  · unfold FinAfterCloseOk; rw [forall_snoc]; exact ⟨hFinAfterClose, trivial⟩
  · unfold AbortCallOk; rw [forall_snoc]
    exact ⟨hAbortCall, fun hab => by rw [hno_abort] at hab; cases hab⟩
  · unfold ReceiveDataOk; rw [forall_snoc]; exact ⟨hRecvData, trivial⟩
  -- 38. AbortCloseOk
  · intro i t0 hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_abort t t0)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hAbortClose i t0 hi' with
      ⟨j, hji, t', hj⟩ | ⟨j, hji, t', bs, err, hj, hrx, htx, hrxs⟩ |
      ⟨j, hji, t', ic, hj, hh, hfl⟩ | ⟨j, hji, t', hj, hlen⟩ | ⟨j, hji, t', hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
    · exact Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩
    · exact Or.inr (Or.inl ⟨j, hji, t', bs, err, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        hrx, by rw [htxs_eq]; exact htx, by rw [hrxs_eq]; exact hrxs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hji, t', ic, by rw [getElem?_snoc_lt (by omega)]; exact hj, hh,
        by rw [take_snoc_of_le (by omega)]; exact hfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlen⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))))
    · have hjl := TcpProtoSpec.lt_of_inResponse hji
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
        by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hab⟩))))
  -- 39. RefusedOk
  · unfold RefusedOk; rw [forall_snoc]; exact ⟨hRefused, trivial⟩
  -- 40. CloseCallOk
  · refine ⟨?_, ?_⟩
    · intro i t0 hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_userClose t t0)
      obtain ⟨j, t', hij, hj, hlive⟩ := hCloseCall.1 i t0 hi'
      exact ⟨j, t', hij, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlive⟩
    · intro i t0 hi hlive hph
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_user t t0 .close)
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
  -- 41. LossDetectedOk
  · unfold LossDetectedOk; rw [forall_snoc]; exact ⟨hLossDet, trivial⟩
  -- 42. SynRequiresOpenOk
  · unfold SynRequiresOpenOk; rw [forall_snoc]; exact ⟨hSynReq, trivial⟩
  -- 43. UserTimeoutOk
  · refine ⟨?_, ?_⟩
    · intro i t0 hi hexp
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_timer t t0)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      refine ⟨fun _ => ?_, fun hi2 => ?_⟩
      · by_cases hi1 : i + 1 < tr.length
        · have hi2' := hnp11_lt i t0 hi1 hi' hexp
          obtain ⟨k, t', hresp, hk, hnos⟩ := (hUserTimeout.1 i t0 hi' hexp).1 (by omega)
          have hltk : k < tr.length := by
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
          refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
            by rw [getElem?_snoc_lt hltk]; exact hk, fun j hj1 hj2 x m hj => ?_⟩
          rw [getElem?_snoc_lt (by omega)] at hj
          exact hnos j hj1 hj2 x m hj
        · have heq : tr.length = i + 1 := by omega
          refine ⟨tr.length, t, ?_, by simp [e], fun j hj1 hj2 _ _ _ => by omega⟩
          rw [heq]; exact inResponse_next (tr ++ [e]) i
      · have hi1 : i + 1 < tr.length := by simp at hi2; omega
        have hi2' := hnp11_lt i t0 hi1 hi' hexp
        obtain ⟨k, t', hresp, hk⟩ := (hUserTimeout.1 i t0 hi' hexp).2 hi2'
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
    · intro i t0 hi hexp hi1
      have hlti : i < tr.length := by simp at hi1; omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      obtain ⟨k, t', hk, hresp⟩ := hnp12 i t0 hi hexp
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
      rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
      · exact Or.inl (by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hri)
      · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
          by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hr1,
          by rw [inResponse_snoc_of_le tr e j k (Nat.le_of_lt hltk)]; exact hr2⟩
  -- 44. ReportSoundOk
  · intro i t0 r hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ct_ne_report t t0 r)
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

/-! ## `HostReads` snoc preservation for `.wire (.closed t .timeout)` -/

private theorem proto_extend_ct (c : Inc Message) (t : Nat) :
    (extendLast c (closeEv t .timeout)).proto = c.proto ++ [.closed t .timeout] := by
  unfold Conn.proto Conn.log extendLast closeEv
  rw [← List.append_assoc, TcpLayerTopDataRfc.entries_append, proj_append]
  rfl

private theorem ended_extend_ct (c : Inc Message) (t : Nat) :
    ended (extendLast c (closeEv t .timeout)).proto = true := by
  rw [proto_extend_ct]
  exact TcpLayerTopHandshakeReclaim.ended_snoc_closed c.proto t .timeout

private theorem tagOk_close_ct (Message : Type) (p : Lookup.Pair Address) (t : Nat) :
    TagOk p (⟨none, none, closeEv t .timeout⟩ : Tagged Message) :=
  ⟨fun _ h => (by cases h), fun h => (by cases h), ⟨fun _ _ _ h => (by cases h), trivial⟩⟩

/-- Lifting `HostReads` across `.wire (.closed t .timeout)` via
`TcpLayerTopRecoverable.hostReads_snoc`. -/
theorem hostReads_snoc_conn_closed_timeout {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat}
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (ht_pre : ∀ r ∈ pre, ∀ last, r.proto.getLast? = some last → last.time ≤ t)
    (hlast_ok : ∀ net, network c.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed
        (entries (c.carried ++ c.own) ++ [.wire (.closed t .timeout)]) c.start.isReopened) :
    let tag : Tagged Message := ⟨none, none, closeEv t .timeout⟩
    HostReads cfgOf secret tolPpm cfg (L ++ [.conn nm tag])
      (csSnoc cs nm pre c (closeEv t .timeout)) := by
  intro tag
  set c' := extendLast c (closeEv t .timeout) with hc'
  have hRec := hR.1 nm hnm
  rw [hcs] at hRec
  obtain ⟨net, hnet, hown_ok, -⟩ := hRec.2.2.2.2.2.2.2.2 c (by simp)
  have hent' : entries c'.log = entries (c.carried ++ c.own) ++ [.wire (.closed t .timeout)] := by
    unfold Conn.log c' extendLast closeEv
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_append]; rfl
  have htr' : EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed (entries c'.log) c.start.isReopened := by
    rw [hent']; exact hlast_ok net hnet
  have hok' : c'.Ok cfgOf secret tolPpm cfg := by
    refine ⟨net, hnet, fun ev hev => ?_, htr'⟩
    simp only [c', extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with h1 | rfl
    · exact hown_ok ev h1
    · trivial
  have hre' : IncReopens cfgOf secret tolPpm (pre ++ [c']) := by
    apply incReopens_extendLast hnet hRec.2.1 hRec.2.2.1 hRec.2.2.2.1
    · exact htr'.2.2.2.2.1
    · rw [proto_extend_ct]
      exact TcpLayerTopHandshakeReclaim.sndState_snoc_closed c.agreed c.proto t .timeout ▸ rfl
    · intro z hz
      rw [proto_extend_ct] at hz
      simp at hz
    · intro r hr
      rw [proto_extend_ct] at hr
      simp at hr
    · intro r hr last hlast ev hev
      dsimp only [closeEv] at hev
      rw [proj_entries_closed] at hev
      simp only [List.mem_singleton] at hev
      subst hev
      exact ht_pre r hr last hlast
  have hnext' : ended c'.toConn.proto = true → nextStart c'.toConn = .fresh := fun _ => by
    unfold nextStart
    rw [show c'.toConn.proto = c.proto ++ [.closed t .timeout] from proto_extend_ct c t]
    simp
  refine hostReads_snoc hR hnm hcs tag ht rfl (tagOk_close_ct Message c.pair t) rfl rfl
    (fun _ _ => by simp [EvOk, tag, closeEv]) hnext' ?_ hok' hre'
  intro p hp
  have hk : total pre + c.own.length + 1 = total pre + c'.own.length := by
    simp [c', extendLast]; omega
  have hlast := current_last c' pre
  rw [← hk] at hlast
  unfold stateOf at hp
  rw [show extendLast c (closeEv t .timeout) = c' from rfl, hlast] at hp
  have hend : ended (proj (entries (c'.carried ++ c'.own))) = true := ended_extend_ct c t
  simp [hend] at hp

/-! ## `NoPendingEndpointObligations` restoration after timeout close + report -/

/-- After appending `[.wire (.closed t .timeout), .report t rep]` (with
`rep = .userTimeout` whenever `userTimeoutExpiredAt` held, and `rep = .aborted`
otherwise), ALL 12 conjuncts of `NoPendingEndpointObligations` hold again! -/
theorem noPendingEndpointObligations_snoc_closed_timeout_report
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {t : Nat} {rep : Report}
    (hrep_ut :
      (userTimeoutExpiredAt a tr t = true → rep = .userTimeout) ∧
      (∀ t0, tr[tr.length - 1]? = some (.timerExpired t0) →
        userTimeoutExpiredAt a (tr.take (tr.length - 1)) t0 = true → rep = .userTimeout))
    (hnp1 : ∀ i x m, tr[i]? = some (.received x m) → x.d.action = .reset → i + 1 < tr.length)
    (hnp2 : ∀ i t0 c, tr[i]? = some (.wire (.closed t0 c)) → (c = .finished ∨ c = .timeWaitDone) → i + 1 < tr.length)
    (hnp3 : ∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
      let p := proj (tr.take i)
      established a (p ++ [.received x]) = true → (peerFinSeq a p).isNone = true →
      ∀ uOff, rxUrgentOffset a p x = some uOff → (receivedStream (tr.take i)).length < uOff →
      (match rcvUpOffset a p with
       | none => true
       | some v => decide (v ≤ (receivedStream (tr.take i)).length) || decide (v < uOff)) = true →
      ∃ k t' n, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.report t' (.urgent n)) ∧
        n = uOff - (receivedStream (tr.take i)).length)
    (hnp4 : ∀ i t0 ic, tr[i]? = some (.icmp t0 ic) → ic.soft = true →
      ic.seqInFlight a (proj (tr.take i)) = true → reportsOn cfg (tr.take i) = true → i + 1 < tr.length)
    (hnp5 : ∀ i t0, tr[i]? = some (.user t0 .close) →
      connectionLive a (tr.take i) reopened = true →
      (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
      i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length))
    (hnp7 : ∀ i t0 y, tr[i]? = some (.lossDetected t0 y) →
      (lossEpisode a (tr.take i)).1 = none →
      ∃ k t' c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t' c) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss)
    (hnp8 : ∀ i x m, tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
      ∃ k t' c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t' c) ∧ c.cwnd ≤ c.ssthresh)
    (hnp9 : ∀ i t0 y, tr[i]? = some (.lossDetected t0 y) →
      let p := proj (tr.take i)
      let ep := lossEpisode a (tr.take i)
      ((ep.1.isSome ∧ 1 < sendCount a p y) ∨
        (ep.1.isNone ∧ ∃ w, ep.2 = some w ∧ le32 w.start y = true ∧ lt32 y w.windowEnd = true)) →
      ∃ k t' c pc, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t' c) ∧
        congestionNow (tr.take i) = some pc ∧
        (c.cwnd < pc.cwnd ∨ pc.cwnd ≤ c.smss) ∧ (c.ssthresh < pc.ssthresh ∨ pc.ssthresh ≤ 2 * c.smss) ∧
        c.cwnd ≤ (if cubicOn (tr.take i) then c.ssthresh else max (pc.cwnd / 2) c.smss) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a p) c.smss)
    (hnp10 : ∀ i j s n x m, i < j → tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
      streamSend a (proj (tr.take i)) s.seg = true → sentOnce a (tr.take j) i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr.take j))) y = true ∧
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
      ∃ k, i < k ∧ k < reactionEnd tr j ∧ ∃ t' r, tr[k]? = some (.rtt t' r))
    (hnp12 : ∀ i t0, tr[i]? = some (.wire (.closed t0 .timeout)) →
      userTimeoutExpiredAt a (tr.take i) t0 = true →
      ∃ k t', tr[k]? = some (.report t' .userTimeout) ∧
        (inResponse tr i k = true ∨
          ∃ j te, j < i ∧ tr[j]? = some (.timerExpired te) ∧
            inResponse tr j i = true ∧ inResponse tr j k = true)) :
    NoPendingEndpointObligations cfg a (tr ++ [.wire (.closed t .timeout), .report t rep]) reopened := by
  let e1 : Entry Message := .wire (.closed t .timeout)
  let e2 : Entry Message := .report t rep
  have hsplit : tr ++ [e1, e2] = (tr ++ [e1]) ++ [e2] := by simp
  have hre_two : ∀ i, i < tr.length → reactionEnd (tr ++ [e1, e2]) i = reactionEnd tr i := by
    intro i hi
    rw [hsplit]
    have hre1 : reactionEnd (tr ++ [e1]) i = reactionEnd tr i :=
      reactionEnd_snoc_nonReaction tr e1 i hi rfl
    have hlt1 : reactionEnd (tr ++ [e1]) i < (tr ++ [e1]).length := by
      rw [hre1]; have := reactionEnd_le_length tr i hi; simp; omega
    rw [reactionEnd_snoc_reaction_of_lt (by simp; omega) hlt1, hre1]
  have hlt_of_ne : ∀ {k : Nat} {e0 : Entry Message},
      (tr ++ [e1, e2])[k]? = some e0 → e0 ≠ e1 → e0 ≠ e2 → k < tr.length := by
    intro k e0 hk hne1 hne2
    have hlen := (List.getElem?_eq_some_iff.mp hk).1; simp at hlen
    by_contra hge
    have hk_cases : k = tr.length ∨ k = tr.length + 1 := by omega
    rcases hk_cases with rfl | rfl
    · rw [List.getElem?_append_right (Nat.le_refl _)] at hk; simp at hk; exact hne1 hk.symm
    · rw [List.getElem?_append_right (by omega)] at hk
      have : tr.length + 1 - tr.length = 1 := by omega
      rw [this] at hk; simp at hk; exact hne2 hk.symm
  have hget_lt : ∀ {k : Nat}, k < tr.length → (tr ++ [e1, e2])[k]? = tr[k]? :=
    fun hk => List.getElem?_append_left hk
  have htake_le : ∀ {k : Nat}, k ≤ tr.length → (tr ++ [e1, e2]).take k = tr.take k :=
    fun hk => List.take_append_of_le_length hk
  have hinResp_le : ∀ {i k : Nat}, k < tr.length → inResponse (tr ++ [e1, e2]) i k = inResponse tr i k := by
    intro i k hk
    rw [hsplit, inResponse_snoc_of_le (tr ++ [e1]) e2 i k (by simp; omega),
      inResponse_snoc_of_le tr e1 i k (Nat.le_of_lt hk)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x m hi hact
    have hlt := hlt_of_ne hi (by intro h; simp [e1] at h) (by intro h; simp [e2] at h)
    rw [hget_lt hlt] at hi; have := hnp1 i x m hi hact; simp; omega
  · intro i t0 c hi hc
    have hlt := hlt_of_ne hi (ct_ne_normal t t0 c hc).symm (by intro h; simp [e2] at h)
    rw [hget_lt hlt] at hi; have := hnp2 i t0 c hi hc; simp; omega
  · intro i x m hi hact; dsimp only; intro hest hfin uOff hu hlt hup
    have hlti := hlt_of_ne hi (by intro h; simp [e1] at h) (by intro h; simp [e2] at h)
    rw [hget_lt hlti] at hi
    rw [htake_le (Nat.le_of_lt hlti)] at hest hfin hu hlt hup ⊢
    obtain ⟨k, t', n, hik, hkre, hk, hn⟩ := hnp3 i x m hi hact hest hfin uOff hu hlt hup
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', n, hik, by rw [hre_two i hlti]; exact hkre, by rw [hget_lt (by omega)]; exact hk, hn⟩
  · intro i t0 ic hi hsoft hfl hrep
    have hlt := hlt_of_ne hi (by intro h; simp [e1] at h) (by intro h; simp [e2] at h)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hfl hrep
    have := hnp4 i t0 ic hi hsoft hfl hrep; simp; omega
  · intro i t0 hi hlive hph
    have hlt := hlt_of_ne hi (by intro h; simp [e1] at h) (by intro h; simp [e2] at h)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨h1, h2⟩ := hnp5 i t0 hi hlive hph
    exact ⟨by simp; omega, fun hq => by have := h2 hq; simp; omega⟩
  · intro i t0 hi y hy r2 hr2 hreach hpa
    have hlt := hlt_of_ne hi (by intro h; simp [e1] at h) (by intro h; simp [e2] at h)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hy hr2 hreach hpa
    simp; omega
  · intro i t0 y hi hep
    have hlt := hlt_of_ne hi (by intro h; simp [e1] at h) (by intro h; simp [e2] at h)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hep ⊢
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hnp7 i t0 y hi hep
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, hik, by rw [hre_two i hlt]; exact hkre, by rw [hget_lt (by omega)]; exact hk, hc⟩
  · intro i x m hi hrep
    have hlt := hlt_of_ne hi (by intro h; simp [e1] at h) (by intro h; simp [e2] at h)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hrep
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hnp8 i x m hi hrep
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, hik, by rw [hre_two i hlt]; exact hkre, by rw [hget_lt (by omega)]; exact hk, hc⟩
  · intro i t0 y hi; dsimp only; intro hcond
    have hlt := hlt_of_ne hi (by intro h; simp [e1] at h) (by intro h; simp [e2] at h)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hcond ⊢
    obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hnp9 i t0 y hi hcond
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, pc, hik, by rw [hre_two i hlt]; exact hkre, by rw [hget_lt (by omega)]; exact hk,
      hpc, h1, h2, h3, h4⟩
  · intro i j s n x m hij hi hj hss hso hocc
    have hltj := hlt_of_ne hj (by intro h; simp [e1] at h) (by intro h; simp [e2] at h)
    have hlti : i < tr.length := by omega
    rw [hget_lt hlti] at hi; rw [hget_lt hltj] at hj
    rw [htake_le (Nat.le_of_lt hlti)] at hss
    rw [htake_le (Nat.le_of_lt hltj)] at hso
    rw [htake_le (Nat.le_of_lt hltj), htake_le (by omega)] at hocc
    obtain ⟨k, hik, hkre, t', r, hk⟩ := hnp10 i j s n x m hij hi hj hss hso hocc
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [hre_two j hltj]; exact hkre, t', r, by rw [hget_lt (by omega)]; exact hk⟩
  · intro i t0 hi hexp
    have hlt := hlt_of_ne hi (by intro h; simp [e1] at h) (by intro h; simp [e2] at h)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hexp
    simp; omega
  · intro i t0 hi hexp
    by_cases hlti : i < tr.length
    · rw [hget_lt hlti] at hi; rw [htake_le (Nat.le_of_lt hlti)] at hexp
      obtain ⟨k, t', hk, hresp⟩ := hnp12 i t0 hi hexp
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      refine ⟨k, t', by rw [hget_lt hltk]; exact hk, ?_⟩
      rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
      · exact Or.inl (by rw [hinResp_le hltk]; exact hri)
      · exact Or.inr ⟨j, te, hji, by rw [hget_lt (by omega)]; exact hj,
          by rw [hinResp_le hlti]; exact hr1, by rw [hinResp_le hltk]; exact hr2⟩
    · have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
      have hi_cases : i = tr.length ∨ i = tr.length + 1 := by omega
      rcases hi_cases with rfl | rfl
      · rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        have ht0 : t = t0 := by cases hi; rfl
        subst ht0
        rw [htake_le (Nat.le_refl _), List.take_length] at hexp
        have hrep_eq : rep = .userTimeout := hrep_ut.1 hexp
        refine ⟨tr.length + 1, t, ?_, Or.inl (inResponse_next (tr ++ [e1, e2]) tr.length)⟩
        rw [List.getElem?_append_right (by omega)]
        have : tr.length + 1 - tr.length = 1 := by omega
        rw [this]; simp [e2, hrep_eq]
      · rw [List.getElem?_append_right (by omega)] at hi
        have : tr.length + 1 - tr.length = 1 := by omega
        rw [this] at hi; simp [e2] at hi

#print axioms endpointTraceUntimed_snoc_closed_timeout
#print axioms hostReads_snoc_conn_closed_timeout
#print axioms noPendingEndpointObligations_snoc_closed_timeout_report

end TcpLayerTopDataRfcTickClose
