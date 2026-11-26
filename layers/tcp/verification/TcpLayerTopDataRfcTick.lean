import TcpLayerTopDataRfcLossHost
import TcpLayerTopRecoverable

/-! # Frozen RFC trace and host-log snoc preservation for `.timerExpired` and `.negativeAdvice`

Pure `TcpProtoSpec` / `HostForm` snoc preservation and observer lemmas for
retransmission/idle timer expiry (`.timerExpired t`) and R1 negative advice
(`.negativeAdvice t`):
* `endpointTraceUntimed_snoc_timerExpired` (all 44 conjuncts, parameterized by
  `NoPendingEndpointObligations`, timestamp monotonicity, and the single new
  `EceTimerOk` lower bound at `k = tr.length`)
* `endpointTraceUntimed_snoc_negativeAdvice` (all 44 conjuncts, zero extra
  side conditions beyond `NoPendingEndpointObligations` and monotonicity)
* `recReads_snoc_last_timerExpired`, `hostReads_snoc_conn_timerExpired`
* `recReads_snoc_last_negativeAdvice`, `hostReads_snoc_conn_negativeAdvice`
* Pure observer snoc lemmas (`proj`, `dupAcks`, `inRecovery`, `lossEpisode`,
  `rtoRecoveryPoint`, `sackedBlocksSinceRto`, `congestionNow`, `sentNew`,
  `written`, `receivedStream`, `lastReductionOffset`, `reducedThisWindow`,
  settings observers, and `connectionLive`).
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataRfcLoss TcpLayerTopDataRfcLossHost

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcTick

variable {Message : Type}

/-! ## Unified predicate `IsTimerOrAdvice` -/

/-- Either `.timerExpired t` or `.negativeAdvice t`: both have `event? = none`,
`isReaction = false`, `input = false`, `isOpen = false`, `addressed = false`,
`ends = false`, and leave `lastCall` / `listens` unchanged. -/
def IsTimerOrAdvice (e : Entry Message) : Prop :=
  (∃ t, e = .timerExpired t) ∨ (∃ t, e = .negativeAdvice t)

theorem isTimerOrAdvice_event?_none {e : Entry Message} (he : IsTimerOrAdvice e) :
    e.event? = none := by
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem isTimerOrAdvice_isReaction_false {e : Entry Message} (he : IsTimerOrAdvice e) :
    e.isReaction = false := by
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

private theorem ta_ne_sent {e : Entry Message} (he : IsTimerOrAdvice e) (s : Tx) (n : SendMore) :
    e ≠ .sent s n := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
private theorem ta_ne_received {e : Entry Message} (he : IsTimerOrAdvice e) (x : Rx) (m : RecvMore) :
    e ≠ .received x m := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
private theorem ta_ne_rtt {e : Entry Message} (he : IsTimerOrAdvice e) (t' r : Nat) :
    e ≠ .rtt t' r := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
private theorem ta_ne_wire {e : Entry Message} (he : IsTimerOrAdvice e) (ev : Event) :
    e ≠ .wire ev := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
private theorem ta_ne_cong {e : Entry Message} (he : IsTimerOrAdvice e) (t' : Nat) (c : CongestionVars) :
    e ≠ .congestion t' c := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
private theorem ta_ne_report {e : Entry Message} (he : IsTimerOrAdvice e) (t' : Nat) (r : Report) :
    e ≠ .report t' r := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
private theorem ta_ne_icmp {e : Entry Message} (he : IsTimerOrAdvice e) (t' : Nat) (ic : IcmpError Message) :
    e ≠ .icmp t' ic := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
private theorem ta_ne_user {e : Entry Message} (he : IsTimerOrAdvice e) (t' : Nat) (c : UserCall) :
    e ≠ .user t' c := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
private theorem ta_ne_loss {e : Entry Message} (he : IsTimerOrAdvice e) (t' : Nat) (y : UInt32) :
    e ≠ .lossDetected t' y := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h

/-! ## `EndpointTraceUntimed` snoc preservation for `.timerExpired` and `.negativeAdvice` -/

theorem endpointTraceUntimed_snoc_timerOrAdvice {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {e : Entry Message}
    (he : IsTimerOrAdvice e)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (htime : ∀ x ∈ tr, x.time ≤ e.time)
    (hEce_new : ∀ t, e = .timerExpired t →
      ∀ i x m, i < tr.length → tr[i]? = some (.received x m) → x.d.action = .process →
        x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True)) →
        (x.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [e]) reopened := by
  have hproj : proj (tr ++ [e]) = proj tr := proj_snoc_none tr e (isTimerOrAdvice_event?_none he)
  have hnr : e.isReaction = false := isTimerOrAdvice_isReaction_false he
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsNew, hValid,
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
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. ShapeOk
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hShape x hx
    · simp only [List.mem_singleton] at hx; subst hx
      rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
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
  -- 5. ValidTraceUntimed
  · rw [hproj]; exact hValid
  -- 6. RttClearOk
  · unfold RttClearOk; rw [forall_snoc]
    exact ⟨hRttClear, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  -- 7. RetransmitTimingOk
  · unfold RetransmitTimingOk; rw [forall_snoc]
    exact ⟨hRetrans, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  -- 8. TimeoutResendOk
  · intro i j t0 hij hi hout
    dsimp only
    intro x m hj hsack hmid hltuna hdata hret z hz
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_sent he x m)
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
    obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (ta_ne_rtt he t0 r)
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
  -- 10. RttPerRttOk
  · intro i j s n x m hij _ hi hj hss hso hocc hsamples
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_received he x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso
    have sampling := (rttSamplingPossible_append a tr [e] i j hltj).mp hsamples
    obtain ⟨k, hik, hkre, t', r, hk⟩ := hnp10 i j s n x m hij hi hj' hss hso hocc sampling
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr e j hltj hnr]; exact hkre,
      t', r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  -- 11. R1Ok
  · intro i j x m z n y0 hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_sent he z n)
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
  -- 12. R2Ok (at i = tr.length, i + 1 < tr.length + 1 is false!)
  · refine ⟨?_, ?_⟩
    · intro j z n hj hss y0 hocc hout r2 hr2
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_sent he z n)
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss hout hr2 ⊢
      exact hR2.1 j z n hj' hss y0 hocc hout r2 hr2
    · intro i t0 hi hi1 y0 hy r2 hr2 hreach hpa
      have hlti : i < tr.length := by simp at hi1; omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hy hr2 hreach hpa
      have hi1' := hnp6 i t0 hi y0 hy r2 hr2 hreach hpa
      obtain ⟨k, t', hresp, hk⟩ := hR2.2 i t0 hi hi1' y0 hy r2 hr2 hreach hpa
      have hltk : k < tr.length := by
        rcases hk with hk | ⟨_, _, hk⟩ <;> exact (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp, ?_⟩
      rcases hk with hk | ⟨hp, hpo, hk⟩
      · exact Or.inl (by rw [getElem?_snoc_lt hltk]; exact hk)
      · exact Or.inr ⟨by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hp,
          by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hpo,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
  -- 13. TimeoutCloseOk
  · intro i t0 cause hcause hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_wire he _)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hTimeoutClose i t0 cause hcause hi' with ⟨j, te, y0, r2, hresp, hj, hrest⟩ | h2 | h3
    · have hji := lt_of_inResponse hresp
      exact Or.inl ⟨j, te, y0, r2,
        by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hrest⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  -- 14. KeepAliveOk
  · unfold KeepAliveOk; rw [forall_snoc]
    exact ⟨hKeepAlive, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  -- 15. CongestionRecordsOk
  · unfold CongestionRecordsOk; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [forall_snoc]; exact ⟨hCongRec.1, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
    · intro i t0 hi hest hcn hout j x m hij hj hss hdata
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hcn hout ⊢
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
      obtain ⟨k, t', c, hk1, hk2, hk, hcw, hss2⟩ :=
        hCongRec.2.1 i t0 hi hest hcn hout j x m hij hj' hss hdata
      exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hcw, hss2⟩
    · intro i x m hi hacks hrec hep pc hpc j s n hij hj hss hdata
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_sent he s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hacks hrec hep hpc
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
      obtain ⟨k, t', c, hk1, hk2, hk, hcw⟩ :=
        hCongRec.2.2.1 i x m hi hacks hrec hep pc hpc j s n hij hj' hss hdata
      exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hcw⟩
    · intro i t0 limit hi pc hpc hcap j s n hij hj hss hdata
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_sent he s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hpc
      rw [take_snoc_of_le (by omega : i + 1 ≤ tr.length)] at hcap
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
      obtain ⟨k, t', c, hk1, hk2, hk⟩ :=
        hCongRec.2.2.2 i t0 limit hi pc hpc hcap j s n hij hj' hss hdata
      exact ⟨k, t', c, hk1, hk2, by rwa [getElem?_snoc_lt (by omega)]⟩
  -- 16. CaPerRttOk
  · intro i j s n x m hij hi hj hss hocc
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_received he x m)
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
  · unfold CwndBoundOk; rw [forall_snoc]
    exact ⟨hCwndBound, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  -- 18. EceTimerOk (conjunct 2 at k = tr.length is hEce_new!)
  · refine ⟨?_, ?_⟩
    · intro i x m hi hact hece hecn hred c hcn hcw j s n hij hj hnew
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_sent he s n)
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
      by_cases hltk : k < tr.length
      · rw [getElem?_snoc_lt hltk] at hk
        have hlti : i < tr.length := by omega
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
        have hno' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with | .timerExpired _ => False | _ => True) := by
          intro j hj1 hj2 e' hj
          exact hno j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
        have hdt := hEceTimer.2 i x m hi hact hece hecn hred c hcn hcw k t0 hik hk hno'
        have hre_le := reactionEnd_le_length tr i hlti
        unfold rtoAtReaction at hdt ⊢
        rw [reactionEnd_snoc_nonReaction tr e i hlti hnr, take_snoc_of_le hre_le]
        exact hdt
      · by_cases heqk : k = tr.length
        · subst heqk
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq] at hk
          have he_te : e = .timerExpired t0 := hk
          rw [getElem?_snoc_lt hik] at hi
          rw [take_snoc_of_le (Nat.le_of_lt hik)] at hecn hcn
          have hno' : ∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
              (match e' with | .timerExpired _ => False | _ => True) := by
            intro j hj1 hj2 e' hj
            exact hno j hj1 hj2 e' (by rw [getElem?_snoc_lt hj2]; exact hj)
          have hdt := hEce_new t0 he_te i x m hik hi hact hece hecn c hcn hcw hno'
          have hre_le := reactionEnd_le_length tr i hik
          unfold rtoAtReaction at hdt ⊢
          rw [reactionEnd_snoc_nonReaction tr e i hik hnr, take_snoc_of_le hre_le]
          exact hdt
        · have : (tr ++ [e]).length ≤ k := by simp; omega
          rw [List.getElem?_eq_none this] at hk; cases hk
  -- 19. EcnResponseOk
  · intro i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hdata
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_sent he s n)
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
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcn hndef hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ :=
        hCwndRed.1 i t0 c pc hi hcn hltcw hndef hect j x m hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t0 hi hest hect j x m hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ :=
        hCwndRed.2.1 i t0 hi hest hect j x m hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_sent he s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hect hcn hred
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ :=
        hCwndRed.2.2.1 i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t0 hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_wire he _)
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
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_received he x m)
      have hi1 := hnp1 i x m hi' hact
      obtain ⟨k, t', hresp, hk⟩ := (hCloseRep i hi1).1 x m hi' hact
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
        by rw [getElem?_snoc_lt hltk, take_snoc_of_le (by omega)]; exact hk⟩
    · intro t0 c hi hc
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_wire he _)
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
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_received he x m)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hfin hu hu_lt hup ⊢
    obtain ⟨k, t', n, hik, hkre, hk, hn⟩ := hnp3 i x m hi' hact hest hfin uOff hu hu_lt hup
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', n, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
  -- 23. SendUrgentOk
  · unfold SendUrgentOk; rw [forall_snoc]
    exact ⟨hSendUrg, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  -- 24. WindowUpdateBackedOk
  · intro i x m hi
    dsimp only
    intro hba hwu hall j t0 n hji hj hack hnsyn hnrst hmid
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_sent he x m)
    rw [getElem?_snoc_lt (by omega)] at hj
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hba hwu hall ⊢
    rw [take_snoc_of_le (by omega)]
    have hmid' : ∀ k, j < k → k < i → ∀ w o, tr[k]? = some (.sent w o) →
        !(w.seg.header.flags.ack && !w.seg.header.flags.syn && !w.seg.header.flags.rst) := by
      intro k hk1 hk2 w o hk
      exact hmid k hk1 hk2 w o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
    exact hWndUpd i x m hi' hba hwu hall j t0 n hji hj hack hnsyn hnrst hmid'
  -- 25. UserCallsStateOk
  · unfold UserCallsStateOk; rw [forall_snoc]
    exact ⟨hUserState, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  -- 26. OpenOk
  · refine ⟨?_, ?_⟩
    · intro i t0 c hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_user he t0 c)
      obtain ⟨ha, hb, hc⟩ := hOpen.1 i t0 c hi'
      refine ⟨?_, ?_, hc⟩
      · intro l hl
        obtain ⟨hnl, hs, hr⟩ := ha l hl
        refine ⟨hnl, ?_, ?_⟩
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hs x m hmem
          · simp only [List.mem_singleton] at hmem; exact absurd hmem.symm (ta_ne_sent he x m)
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hr x m hmem
          · simp only [List.mem_singleton] at hmem; exact absurd hmem.symm (ta_ne_received he x m)
      · intro b r hc0 hb0 hrem j x m hij hj hsyn hnosyn
        obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_sent he x m)
        have hnosyn' : ∀ k, i < k → k < j → ∀ w n, tr[k]? = some (.sent w n) →
            w.seg.header.flags.syn = false := by
          intro k hk1 hk2 w n hk
          exact hnosyn k hk1 hk2 w n (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        obtain ⟨k, s, addr, hk1, hk2, hk, haddr⟩ := hb b r hc0 hb0 hrem j x m hij hj' hsyn hnosyn'
        exact ⟨k, s, addr, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
          fun n hn => haddr n (by rw [getElem?_snoc_lt hltj] at hn; exact hn)⟩
    · intro i t0 c err hi l b r hc0 hinv j x m hij hj hsyn
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      obtain ⟨k, t', l', b', r', hkj, hk⟩ := hOpen.2 i t0 c err hi l b r hc0 hinv j x m hij hj' hsyn
      exact ⟨k, t', l', b', r', hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  -- 27. PushOk
  · unfold PushOk; intro hpf; rw [forall_snoc]
    exact ⟨hPush hpf, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  -- 28. IcmpOk
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i t0 c hi
      obtain ⟨_, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_report he t0 _)
      exact hIcmp.1.1 i t0 c hi'
    · intro i t0 ic hi _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_icmp he t0 ic)
      refine ⟨?_, ?_⟩
      · intro hsoft hfl hrep
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hfl hrep
        have hi1 := hnp4 i t0 ic hi' hsoft hfl hrep
        obtain ⟨t', ht'⟩ := (hIcmp.1.2 i t0 ic hi' hi1).1 hsoft hfl hrep
        exact ⟨t', by rw [getElem?_snoc_lt hi1]; exact ht'⟩
      · intro hsoft k hik hmid
        by_cases hltk : k < tr.length
        · have hi1 : i + 1 < tr.length := by omega
          have hmid' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := by
            intro j hj1 hj2
            obtain ⟨t', r, hj⟩ := hmid j hj1 hj2
            rw [getElem?_snoc_lt (by omega)] at hj
            exact ⟨t', r, hj⟩
          obtain ⟨hs1, hs2⟩ := (hIcmp.1.2 i t0 ic hi' hi1).2 hsoft k hik hmid'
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
            refine ⟨?_, ?_⟩
            · intro x m hk _
              simp only [List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk
              exact absurd hk (ta_ne_sent he x m)
            · intro t' hk
              simp only [List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk
              exact absurd hk (ta_ne_wire he _)
          · have hge : (tr ++ [e]).length ≤ k := by simp; omega
            refine ⟨fun x m hk _ => (by rw [List.getElem?_eq_none hge] at hk; cases hk),
              fun t' hk => (by rw [List.getElem?_eq_none hge] at hk; cases hk)⟩
    · apply hIcmp.2.append_neutral [e]
      · intro k t' ic
        cases k <;> simp [ta_ne_icmp he t' ic]
      · intro k t' n
        cases k <;> simp [ta_ne_wire he (.pathMtuReduced t' n)]
  -- 29. IpFieldsOk
  · unfold IpFieldsOk; rw [forall_snoc]
    exact ⟨hIpFields, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  -- 30. LossRecoveryOk
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t0 y0 hi _ hep
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_loss he t0 y0)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hep ⊢
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hnp7 i t0 y0 hi' hep
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · exact recoveryRoundOk_snoc_nonSend hLossRec.2.1 (ta_ne_sent he)
    · intro i x m hi hrep _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_received he x m)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hnp8 i x m hi' hrep
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · intro i x m hi hrep k t0 c hrek hk hcub hmid pc hpc
      obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (ta_ne_cong he t0 c)
      have hlti : i < tr.length := by have := reactionEnd_gt (tr ++ [e]) i; omega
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
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_received he x' m')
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
    · intro i t0 y0 hi _
      dsimp only
      intro hcond
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_loss he t0 y0)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcond ⊢
      obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := hnp9 i t0 y0 hi' hcond
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hpc, hcw, hss, hcw2, hss2⟩
    · intro i s n ep r hi hss hep hmin
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_sent he s n)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss hep hmin
      rw [List.length_append, List.length_singleton]
      refine Nat.le_trans (Nat.le_of_eq ?_) (hLossRec.2.2.2.2.2.2 i s n ep r hi' hss hep hmin)
      congr 1
      rw [List.range_succ, List.filter_append]
      simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        (simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.append_nil];
         apply List.filter_congr; intro k hk; rw [List.mem_range] at hk;
         rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk)])
  -- 31. LocalAddressOk
  · intro i j x m hij hj
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (ta_ne_sent he x m)
    have hlti : i < tr.length := by omega
    obtain ⟨hs, hr⟩ := hLocalAddr i j x m hij hj'
    exact ⟨fun w n hi => hs w n (by rw [getElem?_snoc_lt hlti] at hi; exact hi),
      fun w n hi => hr w n (by rw [getElem?_snoc_lt hlti] at hi; exact hi)⟩
  -- 32. ReturnRouteFromOptionOk
  · intro x m hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hRetRoute x m hmem
    · simp only [List.mem_singleton] at hmem; exact absurd hmem.symm (ta_ne_received he x m)
  -- 33–37. SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
  · unfold SendDataOk; rw [forall_snoc]
    exact ⟨hSendData, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  · unfold SendAfterCloseOk; rw [forall_snoc]
    exact ⟨hSendAfterClose, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  · unfold FinAfterCloseOk; rw [forall_snoc]
    exact ⟨hFinAfterClose, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  · unfold AbortCallOk; rw [forall_snoc]
    exact ⟨hAbortCall, fun _ => by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  · unfold ReceiveDataOk; rw [forall_snoc]
    exact ⟨hRecvData, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  -- 38. AbortCloseOk
  · intro i t0 hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_wire he _)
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
  -- 39. RefusedOk
  · unfold RefusedOk; rw [forall_snoc]
    exact ⟨hRefused, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  -- 40. CloseCallOk
  · refine ⟨?_, ?_⟩
    · intro i t0 hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_wire he _)
      obtain ⟨j, t', hij, hj, hlive⟩ := hCloseCall.1 i t0 hi'
      exact ⟨j, t', hij, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlive⟩
    · intro i t0 hi hlive hph
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_user he t0 .close)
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
  · unfold LossDetectedOk; rw [forall_snoc]
    exact ⟨hLossDet, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  -- 42. SynRequiresOpenOk
  · unfold SynRequiresOpenOk; rw [forall_snoc]
    exact ⟨hSynReq, by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  -- 43. UserTimeoutOk (at i = tr.length, i + 1 < tr.length + 1 and i + 2 < tr.length + 1 are both false!)
  · refine ⟨?_, ?_⟩
    · intro i t0 hi hexp
      refine ⟨fun hi1 => ?_, fun hi2 => ?_⟩
      · have hlti : i < tr.length := by simp at hi1; omega
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
        have hi2' := hnp11 i t0 hi hexp
        obtain ⟨k, t', hresp, hk, hnos⟩ := (hUserTimeout.1 i t0 hi hexp).1 (by omega)
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk, fun j hj1 hj2 x m hj => ?_⟩
        rw [getElem?_snoc_lt (by omega)] at hj
        exact hnos j hj1 hj2 x m hj
      · have hlti : i < tr.length := by simp at hi2; omega
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
        have hi2' := hnp11 i t0 hi hexp
        obtain ⟨k, t', hresp, hk⟩ := (hUserTimeout.1 i t0 hi hexp).2 hi2'
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
    · intro i t0 hi hexp _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_wire he _)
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
  -- 44. ReportSoundOk
  · refine ⟨?_, timestampOfferOk_snoc (fun s n hs => ta_ne_sent he s n hs |>.elim)
      (fun x m hr _ => ta_ne_received he x m hr |>.elim) hTsOffer,
      hChallenge.snoc_nonReceive (ta_ne_received he),
      hIsn.snoc_nonSend (ta_ne_sent he)⟩
    intro i t0 r hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (ta_ne_report he t0 r)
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

theorem endpointTraceUntimed_snoc_timerExpired {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (htime : ∀ x ∈ tr, x.time ≤ t)
    (hEce_new :
      ∀ i x m, i < tr.length → tr[i]? = some (.received x m) → x.d.action = .process →
        x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True)) →
        (x.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.timerExpired t]) reopened :=
  endpointTraceUntimed_snoc_timerOrAdvice (Or.inl ⟨t, rfl⟩) htr hnp htime (fun t0 ht0 => by
    cases ht0; exact hEce_new)

theorem endpointTraceUntimed_snoc_negativeAdvice {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (htime : ∀ x ∈ tr, x.time ≤ t) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.negativeAdvice t]) reopened :=
  endpointTraceUntimed_snoc_timerOrAdvice (Or.inr ⟨t, rfl⟩) htr hnp htime (fun _ h => by cases h)

/-! ## `RecReads` and `HostReads` snoc preservation for `.timerExpired` and `.negativeAdvice` -/

private theorem linked_snoc_last_tk {before : Option (Conn Message)} {init : List (Conn Message)}
    {last last' : Conn Message}
    (hlk : Linked before (init ++ [last]))
    (hst : last'.start = last.start)
    (hcar : last'.carried = last.carried)
    (hag : last'.agreed = last.agreed) :
    Linked before (init ++ [last']) := by
  induction init generalizing before with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hlk ⊢
      rcases hlk with ⟨⟨hend, hns, hmat⟩, -⟩
      refine ⟨⟨hend, by rw [hst]; exact hns, ?_⟩, trivial⟩
      rw [hst]
      cases h : last.start
      · rw [h] at hmat; rw [hcar]; exact hmat
      · rw [h] at hmat; rw [hcar]; exact hmat
      · rw [h] at hmat; rw [hcar]; exact hmat
      · rw [h] at hmat; rw [hcar, hag]; exact hmat
    | cons b t' =>
      simp only [List.cons_append] at hlk ⊢
      exact ⟨hlk.1, ih hlk.2⟩

private theorem pairsLinked_snoc_last_tk {init : List (Inc Message)} {last : Inc Message}
    {ev : Ev Message} (hpl : PairsLinked (init ++ [last])) :
    PairsLinked (init ++ [{ last with own := last.own ++ [ev] }]) := by
  induction init with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hpl ⊢
      refine ⟨?_, trivial⟩
      rcases hpl.1 with hp | ⟨hs, -⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hs, by simp⟩
    | cons b t' =>
      simp only [List.cons_append] at hpl ⊢
      exact ⟨hpl.1, ih hpl.2⟩

private theorem incAt_append_last_tail_tk (init : List (Inc Message)) (last : Inc Message)
    (k : Nat) (hge : ¬ k < (init.map fun c => c.own).flatten.length)
    (hlt : k < (init.map fun c => c.own).flatten.length + last.own.length) :
    incAt (init ++ [last]) k = some last := by
  induction init generalizing k with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add] at hlt ⊢
    unfold incAt; simp only [hlt, ↓reduceIte]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at hge hlt ⊢
    unfold incAt
    have hna : ¬ (k < a.own.length) := by omega
    simp only [hna, ↓reduceIte]
    exact ih (k - a.own.length) (by omega) (by omega)

private theorem current_append_last_at_end_tk (init : List (Inc Message)) (last : Inc Message) :
    current (init ++ [last]) ((init.map fun c => c.own).flatten.length + last.own.length) =
      some (last, last.carried ++ last.own) := by
  induction init with
  | nil => simp [current]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append]
    cases t with
    | nil =>
      simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero]
      unfold current
      have hge : ¬ (a.own.length + last.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte, current]
      have hsub : a.own.length + last.own.length - a.own.length = last.own.length := by omega
      rw [hsub, List.take_length]
    | cons b t' =>
      simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
      unfold current
      have hge : ¬ (a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length - a.own.length =
          (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length := by omega
      rw [hsub]
      exact ih

private theorem mem_of_mem_subLog_tk {nm : Nat} {log : List (HostEv Message)} {x : Tagged Message}
    (hx : x ∈ subLog nm log) : HostEv.conn nm x ∈ log := by
  induction log with
  | nil => simp [subLog] at hx
  | cons e rest ih =>
    cases e with
    | conn n y =>
      simp only [subLog] at hx
      by_cases hn : n = nm
      · subst hn
        simp only [↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hrest)
      · simp only [hn, ↓reduceIte] at hx
        exact List.mem_cons_of_mem _ (ih hx)
    | _ =>
      simp only [subLog] at hx
      exact List.mem_cons_of_mem _ (ih hx)

private theorem incReopens_snoc_last_none_ev_tk {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (hev_none : e.event? = none)
    (hre : IncReopens cfgOf secret tolPpm (init ++ [last])) :
    IncReopens cfgOf secret tolPpm (init ++ [{ last with own := last.own ++ [.entry e] }]) := by
  have hproto : ({ last with own := last.own ++ [.entry e] } : Inc Message).proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ e hev_none]
  induction init with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hre ⊢
      refine ⟨fun hs net hnet => ?_, trivial⟩
      have := hre.1 hs net hnet
      simpa only [hproto] using this
    | cons b t' =>
      cases t' with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hre ⊢
        refine ⟨fun hs net hnet => ?_, ?_⟩
        · have := hre.1 hs net hnet
          unfold resumedOwn at this ⊢
          simp only [List.map_cons, List.map_nil] at this ⊢
          by_cases hres : last.start.isResumed = true
          · simp only [hres, ↓reduceIte] at this ⊢
            rw [entries_snoc_entry, proj_snoc_none _ e hev_none]
            exact this
          · simp only [hres, ↓reduceIte] at this ⊢
            exact this
        · exact ih hre.2
      | cons c t'' =>
        simp only [List.cons_append] at hre ⊢
        exact ⟨hre.1, ih hre.2⟩

private theorem listens_snoc_timerOrAdvice (l : List (Ev Message)) (e : Entry Message)
    (he : IsTimerOrAdvice e) :
    listens (l ++ [.entry e]) = listens l := by
  unfold listens
  rw [entries_snoc_entry]
  unfold lastCall
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

private theorem stateOf_append_last_snoc_ta_end (init : List (Inc Message))
    (last : Inc Message) (e : Entry Message) (he : IsTimerOrAdvice e)
    (aw : Option (Lookup.Awaits Address)) :
    let n := (init.map fun c => c.own).flatten.length + last.own.length
    stateOf (init ++ [{ last with own := last.own ++ [.entry e] }]) (n + 1) aw =
    stateOf (init ++ [last]) n aw := by
  intro n
  have h1 := current_append_last_snoc_end init last (.entry e)
  have h2 := current_append_last_at_end_tk init last
  unfold stateOf
  rw [h1, h2]
  have hproj : proj (entries (last.carried ++ (last.own ++ [.entry e]))) =
      proj (entries (last.carried ++ last.own)) := by
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ _ (isTimerOrAdvice_event?_none he)]
  have hlis : listens (last.carried ++ (last.own ++ [.entry e])) =
      listens (last.carried ++ last.own) := by
    rw [← List.append_assoc]; exact listens_snoc_timerOrAdvice _ e he
  have hact : activeOpen (last.carried ++ (last.own ++ [.entry e])) =
      activeOpen (last.carried ++ last.own) := by
    rw [← List.append_assoc]; unfold activeOpen; rw [entries_snoc_entry]; unfold lastCall
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  simp only [hproj, hlis, hact]

theorem recReads_snoc_last_timerOrAdvice {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {init : List (Inc Message)} {last : Inc Message}
    {e : Entry Message} (he : IsTimerOrAdvice e)
    (hrec : RecReads cfgOf secret tolPpm cfg tl (init ++ [last]))
    (htime : ∀ x ∈ tl, ∀ tx, x.ev.time = some tx → tx ≤ e.time)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [e]) last.start.isReopened) :
    let tagPair : Option (Lookup.Pair Address) :=
      if (Ev.entry e).addressed then some last.pair else none
    RecReads cfgOf secret tolPpm cfg (tl ++ [⟨tagPair, none, .entry e⟩])
      (init ++ [{ last with own := last.own ++ [.entry e] }]) := by
  intro tagPair
  let last' : Inc Message := { last with own := last.own ++ [.entry e] }
  have hnone := isTimerOrAdvice_event?_none he
  have hproj_eq : last'.proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) =
      proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry]
    exact proj_snoc_none _ _ hnone
  obtain ⟨hfirst, hlink, hpl, hreo, hlast_end, hmap, hpw, htags, hoks⟩ := hrec
  have hlen_tl : tl.length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have hm := congrArg List.length hmap
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at hm
    exact hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c0, rest, heq, hst, hcar⟩ := hfirst
    cases init with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨last', [], rfl, hst, hcar⟩
    | cons a tail =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨a, tail ++ [last'], rfl, hst, hcar⟩
  · rw [List.map_append, List.map_singleton] at hlink ⊢
    exact linked_snoc_last_tk hlink rfl rfl rfl
  · exact pairsLinked_snoc_last_tk hpl
  · exact incReopens_snoc_last_none_ev_tk hnone hreo
  · intro c hc hend
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hc
    simp only [List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hprev := hlast_end last (by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
    have hns : nextStart last'.toConn = nextStart last.toConn := by
      unfold nextStart; rw [hproj_eq]
    rw [hns]
    exact hprev (by rw [← hproj_eq]; exact hend)
  · simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton] at hmap ⊢
    rw [hmap, List.append_assoc]
  · rw [List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [Ev.time, Option.some.injEq] at htb; subst htb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact htime x hx ta hta
  · intro k x hx
    by_cases hlt : k < tl.length
    · rw [getElem?_snoc_lt hlt] at hx
      obtain ⟨c, hinc, htok⟩ := htags k x hx
      have hinc_eq := incAt_append_last_snoc init last (.entry e) k (by omega)
      rw [hinc] at hinc_eq
      by_cases hlt_i : k < (init.map fun d => d.own).flatten.length
      · simp only [hlt_i, ↓reduceIte, Option.map_some] at hinc_eq
        exact ⟨c, hinc_eq, htok⟩
      · simp only [hlt_i, ↓reduceIte, Option.map_some] at hinc_eq
        have hc_eq : c = last := by
          have := incAt_append_last_tail_tk init last k hlt_i (by omega)
          rw [this] at hinc; exact (Option.some.inj hinc).symm
        subst hc_eq
        exact ⟨last', hinc_eq, htok⟩
    · by_cases heq : k = tl.length
      · subst heq
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        refine ⟨last', ?_, ?_⟩
        · rw [hlen_tl]; exact incAt_append_last_at_end init last (.entry e)
        · rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · dsimp only [tagPair, Ev.addressed]
            exact ⟨fun _ h => (by cases h), fun h => (by cases h), ⟨fun _ _ _ h => (by cases h), trivial⟩⟩
          · dsimp only [tagPair, Ev.addressed]
            exact ⟨fun p hp => (by cases hp; rfl), fun _ => rfl, ⟨fun _ _ _ h => (by cases h), trivial⟩⟩
      · have hge : (tl ++ [(⟨tagPair, none, .entry e⟩ : Tagged Message)]).length ≤ k := by simp; omega
        rw [List.getElem?_eq_none hge] at hx; cases hx
  · intro c hc
    rw [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hoks c (List.mem_append_left _ hc)
    · obtain ⟨net, hnet, hok, -⟩ := hoks last (List.mem_append_right _ List.mem_cons_self)
      refine ⟨net, hnet, ?_, ?_⟩
      · intro ev hev
        simp only [last', List.mem_append, List.mem_singleton] at hev
        rcases hev with hev | rfl
        · exact hok ev hev
        · rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
      · simp only [last', Inc.toConn, Conn.log, ← List.append_assoc, entries_snoc_entry]
        exact hlast_ok net hnet

theorem hostReads_snoc_conn_timerOrAdvice {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message}
    {e : Entry Message} (he : IsTimerOrAdvice e)
    (hhr : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ e.time)
    (hnot_tl : ended last.proto = true → nextStart last.toConn ≠ .listen)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [e]) last.start.isReopened) :
    let tagPair : Option (Lookup.Pair Address) :=
      if (Ev.entry e).addressed then some last.pair else none
    let ev : HostEv Message := .conn nm ⟨tagPair, none, .entry e⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry e] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' := by
  intro tagPair ev cs'
  obtain ⟨hrecs, hevok, ⟨hopen1, hopen2⟩, huniq, hact, hlistUniq, htoListen, hpw⟩ := hhr
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  have hsub_len : (subLog nm log).length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have hm := congrArg List.length hrec_nm.2.2.2.2.2.1
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at hm
    exact hm
  have hsub_le : ∀ i, i ≤ log.length → (subLog nm (log.take i)).length ≤ (subLog nm log).length := by
    intro i hi
    have hsplit : log = log.take i ++ log.drop i := (List.take_append_drop i log).symm
    conv_rhs => rw [hsplit, subLog_append, List.length_append]
    omega
  have hrecAt_le : ∀ i n, i ≤ log.length →
      recordAt cs' ((log ++ [ev]).take i) n = recordAt cs (log.take i) n := by
    intro i n hi
    rw [take_snoc_of_le hi]
    unfold recordAt
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm]
      exact stateOf_append_last_snoc_le init last (.entry e)
        (subLog n (log.take i)).length (awaitsAt n (log.take i)) (by have := hsub_le i hi; omega)
    · simp only [cs', hn, ↓reduceIte]
  have hisOpen_false : Ev.isOpen (.entry e) = false := by
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hrecAt_end : ∀ n, recordAt cs' (log ++ [ev]) n = recordAt cs log n := by
    intro n
    unfold recordAt
    rw [awaitsAt_snoc_nonOpen n nm log ⟨tagPair, none, .entry e⟩ hisOpen_false]
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm, subLog_append]
      simp only [ev, subLog, ↓reduceIte, List.length_append, List.length_singleton, hsub_len]
      exact stateOf_append_last_snoc_ta_end init last e he (awaitsAt n log)
    · simp only [cs', hn, ↓reduceIte]
      rw [subLog_append]
      have hne : nm ≠ n := Ne.symm hn
      simp only [ev, subLog, hne, ↓reduceIte, List.append_nil]
  have hheld_le : ∀ i, i ≤ log.length → held cs' ((log ++ [ev]).take i) = held cs (log.take i) := by
    intro i hi
    unfold held
    have htk : (log ++ [ev]).take i = log.take i := take_snoc_of_le hi
    have hrec_eq : ∀ n, recordAt cs' (log.take i) n = recordAt cs (log.take i) n := fun n => by
      have h := hrecAt_le i n hi
      rwa [htk] at h
    rw [htk]
    congr 1
    · apply List.flatMap_congr; intro n _; rw [hrec_eq n]
    · apply List.flatMap_congr; intro n _; rw [hrec_eq n]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [names_append] at hn
    simp only [ev, names, List.mem_append, List.mem_singleton] at hn
    by_cases heq : n = nm
    · subst heq
      simp only [cs', ↓reduceIte]
      rw [subLog_append]
      simp only [ev, subLog, ↓reduceIte]
      refine recReads_snoc_last_timerOrAdvice he hrec_nm ?_ hlast_ok
      intro x hx tx htx
      exact htime (.conn n x) (mem_of_mem_subLog_tk hx) tx htx
    · have hn' : n ∈ names log := by rcases hn with h | h; exact h; exact absurd h heq
      simp only [cs', heq, ↓reduceIte]
      rw [subLog_append]
      have hne : nm ≠ n := Ne.symm heq
      simp only [ev, subLog, hne, ↓reduceIte, List.append_nil]
      exact hrecs n hn'
  · intro i e0 hi
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      have h0 := hevok i e0 hi
      have hh : held cs' ((log ++ [ev]).take i) = held cs (log.take i) := hheld_le i (Nat.le_of_lt hlt)
      have hholds : ∀ n w, Holds cs' ((log ++ [ev]).take i) n w ↔ Holds cs (log.take i) n w := by
        intro n w; cases w <;> simp [Holds, hrecAt_le i n (Nat.le_of_lt hlt)]
      have hts : ∀ n, tsForNewAt cs' ((log ++ [ev]).take i) n = tsForNewAt cs (log.take i) n := by
        intro n
        rw [take_snoc_of_le (Nat.le_of_lt hlt)]
        have read (rows : Nat → List (Inc Message)) :
            tsForNewAt rows (log.take i) n =
              (((current (rows n) (subLog n (log.take i)).length).map TcpLayerTopRecoverable.key).map
                (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
          unfold tsForNewAt
          generalize current (rows n) (subLog n (log.take i)).length = cur
          cases cur <;> rfl
        rw [read cs', read cs]
        by_cases hn : n = nm
        · subst hn
          simp only [cs', ↓reduceIte]
          rw [hcs_nm]
          have same := TcpLayerTopRecoverable.current_key_extend last (.entry e) init
            (subLog n (log.take i)).length
            (by have := hsub_le i (Nat.le_of_lt hlt); simpa [TcpLayerTopRecoverable.total, hsub_len] using this)
          exact congrArg (fun cur => (cur.map (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false) same
        · simp only [cs', hn, ↓reduceIte]
      cases e0 with
      | conn n x =>
        simp only [EvOk] at h0 ⊢
        cases hx : x.ev with
        | entry en =>
          cases en with
          | received r m =>
            cases hp : x.pair with
            | none => simp only [hx, hp]
            | some p =>
              simp only [hx, hp] at h0 ⊢
              obtain ⟨w, hd, hho, hl⟩ := h0
              exact ⟨w, by rw [hh]; exact hd, (hholds n w).mpr hho, hl⟩
          | icmp t0 ic =>
            simp only [hx] at h0 ⊢
            obtain ⟨p, h1, h2, hho, h3⟩ := h0
            exact ⟨p, h1, h2, (hholds n (.tcb p)).mpr hho, h3⟩
          | _ => simp only [hx]
        | dropped t0 s err =>
          cases hp : x.pair with
          | none => simp only [hx, hp]
          | some p =>
            simp only [hx, hp] at h0 ⊢
            exact (hholds n (.tcb p)).mpr h0
        | reset t0 s err =>
          cases hp : x.pair with
          | none => simp only [hx, hp]
          | some p =>
            simp only [hx, hp] at h0 ⊢
            exact (hholds n (.tcb p)).mpr h0
      | closed t0 a rep => simp only [EvOk] at h0 ⊢; rw [hh]; exact h0
      | listen t0 n a rep =>
        simp only [EvOk] at h0 ⊢
        obtain ⟨ha, hb, hc, l, hd, hho, hl⟩ := h0
        exact ⟨ha, hb, hc, l, by rw [hh]; exact hd, (hholds n (.listen l)).mpr hho,
          by rw [hts n]; exact hl⟩
      | ignored t0 a => simp only [EvOk] at h0 ⊢; rw [hh]; exact h0
      | discarded t0 src dst s err => exact h0
      | refused t0 l la why => exact h0
    · by_cases heq : i = log.length
      · subst heq; simp at hi; subst hi
        dsimp only [ev, EvOk]
        rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  · intro i n x hi hpass j hji x' hj
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      rw [getElem?_snoc_lt (by omega)] at hj
      exact hopen1 i n x hi hpass j hji x' hj
    · by_cases heq : i = log.length
      · subst heq; simp at hi; dsimp only [ev] at hi; cases hi
        obtain ⟨t0, la, h0⟩ := hpass
        rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h0
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  · intro i t0 l la hi
    have hlt : i < log.length := by
      by_contra hge
      by_cases heq : i = log.length
      · subst heq; simp at hi
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)]
    obtain ⟨n, hn, c, evs, hcur, hend, hp1, hp2, hdisj⟩ := hopen2 i t0 l la hi
    by_cases heqn : n = nm
    · subst heqn
      have hcur_eq := current_append_last_snoc_le init last (.entry e)
        (subLog n (log.take i)).length (by have := hsub_le i (Nat.le_of_lt hlt); omega)
      dsimp only at hcur_eq
      rw [hcs_nm] at hcur; rw [hcur] at hcur_eq
      cases hcur' : current (init ++ [{ last with own := last.own ++ [.entry e] }])
          (subLog n (log.take i)).length with
      | none => rw [hcur'] at hcur_eq; simp at hcur_eq
      | some p =>
        rw [hcur'] at hcur_eq
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcur_eq
        rcases hcur_eq with ⟨hp_eq, ha_eq, hevs_eq⟩
        refine ⟨n, hn, p.1, p.2, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [cs', ↓reduceIte]; exact hcur'
        · rw [hevs_eq]; exact hend
        · rw [ha_eq, hevs_eq]; exact hp1
        · rw [ha_eq, hevs_eq]; exact hp2
        · rw [ha_eq, hevs_eq, hp_eq]; exact hdisj
    · exact ⟨n, hn, c, evs, by simp only [cs', heqn, ↓reduceIte]; exact hcur, hend, hp1, hp2, hdisj⟩
  · intro i n1 n2 p hne h1 h2
    by_cases hi : i ≤ log.length
    · rw [hrecAt_le i n1 hi] at h1; rw [hrecAt_le i n2 hi] at h2
      exact huniq i n1 n2 p hne h1 h2
    · have hge : (log ++ [ev]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge, hrecAt_end n1] at h1
      rw [List.take_of_length_le hge, hrecAt_end n2] at h2
      have h1' : p ∈ (recordAt cs (log.take log.length) n1).tcbs := by simpa [List.take_length] using h1
      have h2' : p ∈ (recordAt cs (log.take log.length) n2).tcbs := by simpa [List.take_length] using h2
      exact huniq log.length n1 n2 p hne h1' h2'
  · intro i n x t0 l b r p hi hx hp n' hne
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      rw [hrecAt_le i n' (Nat.le_of_lt hlt)]
      apply hact i n x t0 l b r p hi hx _ n' hne
      rcases hp with hp | ⟨c, hinc, hcp⟩
      · exact Or.inl hp
      · rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hinc
        by_cases heqn : n = nm
        · subst heqn
          simp only [cs', ↓reduceIte] at hinc
          have hsub_lt : (subLog n (log.take i)).length < (subLog n log).length := by
            have hsplit : log = log.take i ++ log[i]'(hlt) :: log.drop (i + 1) := by
              conv_lhs => rw [← List.take_append_drop i log]
              congr 1; exact (List.getElem_cons_drop hlt).symm
            have hhi : log[i]'(hlt) = HostEv.conn n x := by
              have := List.getElem?_eq_getElem hlt; rw [hi] at this; exact (Option.some.inj this).symm
            conv_rhs => rw [hsplit, hhi, subLog_append]
            simp [subLog]
          have hinc_eq := incAt_append_last_snoc init last (.entry e)
            (subLog n (log.take i)).length (by omega)
          rw [hinc] at hinc_eq
          cases hinc0 : incAt (init ++ [last]) (subLog n (log.take i)).length with
          | none => rw [hinc0] at hinc_eq; simp at hinc_eq
          | some c0 =>
            rw [hinc0] at hinc_eq
            simp only [Option.map_some, Option.some.injEq] at hinc_eq
            refine Or.inr ⟨c0, by rw [hcs_nm]; exact hinc0, ?_⟩
            by_cases hlt_i : (subLog n (log.take i)).length < (init.map fun d => d.own).flatten.length
            · simp only [hlt_i, ↓reduceIte] at hinc_eq; rw [← hinc_eq]; exact hcp
            · simp only [hlt_i, ↓reduceIte] at hinc_eq
              have hc0_eq : c0 = last := by
                have := incAt_append_last_tail_tk init last (subLog n (log.take i)).length hlt_i (by omega)
                rw [this] at hinc0; exact (Option.some.inj hinc0).symm
              rw [hc0_eq]; rw [hinc_eq] at hcp; exact hcp
        · simp only [cs', heqn, ↓reduceIte] at hinc
          exact Or.inr ⟨c, hinc, hcp⟩
    · by_cases heq : i = log.length
      · subst heq; simp at hi; dsimp only [ev] at hi; cases hi
        rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hx
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  -- Listener uniqueness: no record's listening set changes.
  · intro i n1 n2 aw1 aw2 hne h1 h2
    by_cases hi : i ≤ log.length
    · rw [hrecAt_le i n1 hi] at h1
      rw [hrecAt_le i n2 hi] at h2
      exact hlistUniq i n1 n2 aw1 aw2 hne h1 h2
    · have hge : (log ++ [ev]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge, hrecAt_end n1] at h1
      rw [List.take_of_length_le hge, hrecAt_end n2] at h2
      have h1' : aw1 ∈ (recordAt cs (log.take log.length) n1).listening := by simpa [List.take_length] using h1
      have h2' : aw2 ∈ (recordAt cs (log.take log.length) n2).listening := by simpa [List.take_length] using h2
      exact hlistUniq log.length n1 n2 aw1 aw2 hne h1' h2'
  -- `ToListenOk`: every ended log's prefix lies inside `log`, where the records are unchanged.
  · intro n hn idx c hget hend hns
    have hn_log : n ∈ names log := by
      rw [names_append] at hn
      simp only [ev, names, List.mem_append, List.mem_singleton] at hn
      rcases hn with h | rfl
      · exact h
      · exact hmem
    have hrec_n := hrecs n hn_log
    have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n log).length →
        ((∃ aw, awaitsAt n (hostPrefixAt n (log ++ [ev]) k) = some aw ∧
          otherListenerAt cs' (hostPrefixAt n (log ++ [ev]) k) n aw) ↔
        (∃ aw, awaitsAt n (hostPrefixAt n log k) = some aw ∧
          otherListenerAt cs (hostPrefixAt n log k) n aw)) := by
      intro k hk1 hkle
      rw [hostPrefixAt_append_left n log [ev] k hk1 hkle]
      obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n log k
      have hrec_m : ∀ n', recordAt cs' (log.take m) n' = recordAt cs (log.take m) n' := fun n' => by
        have h := hrecAt_le m n' hm
        rwa [take_snoc_of_le hm] at h
      rw [htk]
      constructor
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrec_m nm'], hov⟩
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrec_m nm'], hov⟩
    by_cases heqn : n = nm
    · subst heqn
      simp only [cs', ↓reduceIte] at hget ⊢
      by_cases hidx : idx < init.length
      · have hget_old : (cs n)[idx]? = some c := by
          rw [hcs_nm, List.getElem?_append_left hidx]
          rwa [List.getElem?_append_left hidx] at hget
        have htake_eq : (init ++ [{ last with own := last.own ++ [Ev.entry e] }]).take (idx + 1) =
            (cs n).take (idx + 1) := by
          rw [hcs_nm, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤
            (subLog n log).length := by
          rw [foldl_own_length_eq, Nat.zero_add, hsub_len, hcs_nm,
            List.take_append_of_le_length (by omega)]
          have : ((init.take (idx + 1)).map fun x => x.own).flatten.length ≤
              (init.map fun x => x.own).flatten.length := by
            conv_rhs => rw [← List.take_append_drop (idx + 1) init]
            simp only [List.map_append, List.flatten_append, List.length_append]
            omega
          omega
        have h0 := htoListen n hn_log idx c hget_old hend hns
        have hbe := hblocked_eq _ hk1 hkle
        rw [htake_eq]
        by_cases hnext_lt : idx + 1 < init.length
        · have h1 : (init ++ [{ last with own := last.own ++ [Ev.entry e] }])[idx + 1]? =
              (cs n)[idx + 1]? := by
            rw [hcs_nm, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
          rw [h1]
          cases h2 : (cs n)[idx + 1]? with
          | none => rw [h2] at h0; exact hbe.mpr h0
          | some d =>
            rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hidx_eq : idx + 1 = init.length := by omega
          have h1 : (init ++ [{ last with own := last.own ++ [Ev.entry e] }])[idx + 1]? =
              some { last with own := last.own ++ [Ev.entry e] } := by
            rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
          have h2 : (cs n)[idx + 1]? = some last := by
            rw [hcs_nm, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
          rw [h1]; rw [h2] at h0
          exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
      · have hidx_eq : idx = init.length := by
          have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [List.length_append, List.length_singleton] at hlt
          omega
        subst hidx_eq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        have hproto_eq : ({ last with own := last.own ++ [Ev.entry e] } : Inc Message).toConn.proto =
            last.proto := by
          show proj (entries (last.carried ++ (last.own ++ [.entry e]))) =
            proj (entries (last.carried ++ last.own))
          rw [← List.append_assoc, entries_snoc_entry]
          exact proj_snoc_none _ _ (isTimerOrAdvice_event?_none he)
        have hns_eq : nextStart ({ last with own := last.own ++ [Ev.entry e] } : Inc Message).toConn =
            nextStart last.toConn := by
          unfold nextStart
          rw [hproto_eq]
        have hend' : ended last.proto = true := by
          rw [← hproto_eq]; exact hend
        rw [hns_eq] at hns
        exact absurd hns (hnot_tl hend')
    · simp only [cs', heqn, ↓reduceIte] at hget ⊢
      have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
        foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
      have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤
          (subLog n log).length := by
        rw [foldl_own_length_eq, Nat.zero_add]
        have hm := congrArg List.length hrec_n.2.2.2.2.2.1
        simp only [List.length_map] at hm
        rw [hm]
        conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
        simp only [List.map_append, List.flatten_append, List.length_append]
        omega
      have h0 := htoListen n hn_log idx c hget hend hns
      have hbe := hblocked_eq _ hk1 hkle
      cases h2 : (cs n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mpr h0
      | some d =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    dsimp only [ev] at htb
    simp only [HostEv.time, Ev.time, Option.some.injEq] at htb; subst htb
    exact htime a ha ta hta

theorem hostReads_snoc_conn_timerExpired {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message} {t : Nat}
    (hhr : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ t)
    (hnot_tl : ended last.proto = true → nextStart last.toConn ≠ .listen)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.timerExpired t]) last.start.isReopened) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry (.timerExpired t)⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.timerExpired t)] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' :=
  hostReads_snoc_conn_timerOrAdvice (Or.inl ⟨t, rfl⟩) hhr hmem hcs_nm htime hnot_tl hlast_ok

theorem hostReads_snoc_conn_negativeAdvice {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message} {t : Nat}
    (hhr : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ t)
    (hnot_tl : ended last.proto = true → nextStart last.toConn ≠ .listen)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.negativeAdvice t]) last.start.isReopened) :
    let ev : HostEv Message := .conn nm ⟨some last.pair, none, .entry (.negativeAdvice t)⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.negativeAdvice t)] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' :=
  hostReads_snoc_conn_timerOrAdvice (Or.inr ⟨t, rfl⟩) hhr hmem hcs_nm htime hnot_tl hlast_ok

/-! ## Pure endpoint observer snoc lemmas for `.timerExpired` and `.negativeAdvice` -/

theorem proj_snoc_timerOrAdvice (tr : List (Entry Message)) (e : Entry Message)
    (he : IsTimerOrAdvice e) :
    proj (tr ++ [e]) = proj tr :=
  proj_snoc_none tr e (isTimerOrAdvice_event?_none he)

theorem dupAcks_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    dupAcks a (tr ++ [.timerExpired t]) = 0 := by
  unfold dupAcks; rw [prefixes_snoc, List.foldl_append]; rfl

theorem dupAcks_snoc_negativeAdvice (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    dupAcks a (tr ++ [.negativeAdvice t]) = dupAcks a tr := by
  unfold dupAcks; rw [prefixes_snoc, List.foldl_append]; rfl

theorem inRecovery_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    inRecovery a (tr ++ [.timerExpired t]) = false := by
  unfold inRecovery; rw [prefixes_snoc, List.foldl_append]; rfl

theorem inRecovery_snoc_negativeAdvice (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    inRecovery a (tr ++ [.negativeAdvice t]) = inRecovery a tr := by
  unfold inRecovery; rw [prefixes_snoc, List.foldl_append]; rfl

theorem lossEpisode_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    lossEpisode a (tr ++ [.timerExpired t]) =
      (none, match (lossEpisode a tr).1 with
        | some ep =>
          let st := sndState a (proj tr)
          some { start := ep.recover, windowEnd := st.nxt + UInt32.ofNat (max ep.flight 1) }
        | none => (lossEpisode a tr).2) := by
  unfold lossEpisode
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem lossEpisode_snoc_negativeAdvice (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    lossEpisode a (tr ++ [.negativeAdvice t]) = lossEpisode a tr := by
  unfold lossEpisode; rw [prefixes_snoc, List.foldl_append]; rfl

theorem sackedBlocksSinceRto_snoc_timerExpired (tr : List (Entry Message)) (t : Nat) :
    sackedBlocksSinceRto (tr ++ [.timerExpired t]) = [] := by
  unfold sackedBlocksSinceRto; rw [List.foldl_append]; rfl

theorem sackedBlocksSinceRto_snoc_negativeAdvice (tr : List (Entry Message)) (t : Nat) :
    sackedBlocksSinceRto (tr ++ [.negativeAdvice t]) = sackedBlocksSinceRto tr := by
  unfold sackedBlocksSinceRto; rw [List.foldl_append]; rfl

theorem congestionNow_snoc_timerOrAdvice (tr : List (Entry Message)) (e : Entry Message)
    (he : IsTimerOrAdvice e) :
    congestionNow (tr ++ [e]) = congestionNow tr := by
  unfold congestionNow
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem sentNew_snoc_timerOrAdvice (a : Agreed) (tr : List (Entry Message)) (e : Entry Message)
    (he : IsTimerOrAdvice e) :
    sentNew a (tr ++ [e]) = sentNew a tr := by
  unfold sentNew
  rw [prefixes_snoc, List.map_append, List.sum_append]
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem written_snoc_timerOrAdvice (tr : List (Entry Message)) (e : Entry Message)
    (he : IsTimerOrAdvice e) :
    written (tr ++ [e]) = written tr := by
  unfold written sendStream
  rw [List.filterMap_append]
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem receivedStream_snoc_timerOrAdvice (tr : List (Entry Message)) (e : Entry Message)
    (he : IsTimerOrAdvice e) :
    receivedStream (tr ++ [e]) = receivedStream tr := by
  unfold receivedStream
  rw [List.filterMap_append]
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem lastReductionOffset_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    lastReductionOffset a (tr ++ [.timerExpired t]) = some (sentNew a tr) := by
  unfold lastReductionOffset
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem lastReductionOffset_snoc_negativeAdvice (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    lastReductionOffset a (tr ++ [.negativeAdvice t]) = lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem reducedThisWindow_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    reducedThisWindow a (tr ++ [.timerExpired t]) = true := by
  unfold reducedThisWindow
  rw [lastReductionOffset_snoc_timerExpired, sentNew_snoc_timerOrAdvice a tr _ (Or.inl ⟨t, rfl⟩)]
  simp

theorem settings_snoc_timerOrAdvice (cfg : EndpointConfig) (tr : List (Entry Message))
    (e : Entry Message) (he : IsTimerOrAdvice e) :
    nagleOn cfg (tr ++ [e]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [e]) = cubicOn tr ∧
    r2Now cfg (tr ++ [e]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [e]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [e]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [e]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [e]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [e]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [e]) = openedPassively tr ∧
    listening (tr ++ [e]) = listening tr := by
  have hlc : ∀ {α : Type} (f : UserCall → Option α), lastCall (tr ++ [e]) f = lastCall tr f := by
    intro α f
    unfold lastCall
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nagleOn; rw [hlc]
  · unfold cubicOn; rw [hlc]
  · unfold r2Now; rw [hlc]
  · unfold userTimeoutNow; rw [hlc]
  · unfold keepAliveNow; rw [hlc]
  · unfold reportsOn; rw [hlc]
  · unfold diffservNow; rw [hlc]
  · unfold ttlNow; rw [hlc]
  · unfold openedPassively; rw [hlc]
  · unfold listening; rw [hlc, proj_snoc_timerOrAdvice tr e he]

theorem connectionLive_snoc_timerOrAdvice (a : Agreed) (tr : List (Entry Message))
    (reopened : Bool) (e : Entry Message) (he : IsTimerOrAdvice e) :
    connectionLive a (tr ++ [e]) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  rw [proj_snoc_timerOrAdvice tr e he, List.any_append]
  have hno : e.openCall = false := by
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  simp [hno]

#print axioms endpointTraceUntimed_snoc_timerExpired
#print axioms endpointTraceUntimed_snoc_negativeAdvice
#print axioms hostReads_snoc_conn_timerExpired
#print axioms hostReads_snoc_conn_negativeAdvice
#print axioms lossEpisode_snoc_timerExpired
#print axioms reducedThisWindow_snoc_timerExpired
#print axioms settings_snoc_timerOrAdvice
#print axioms connectionLive_snoc_timerOrAdvice

end TcpLayerTopDataRfcTick
