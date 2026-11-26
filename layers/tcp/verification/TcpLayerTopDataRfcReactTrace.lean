import TcpLayerTopDataRfcReact

/-! # Frozen `EndpointTraceUntimed` snoc preservation for non-wire reaction entries

Proves `endpointTraceUntimed_snoc_nonWireReact`: appending any non-wire reaction
entry `e` (`.rtt t r`, `.congestion t c`, or `.report t rep`) inside an open
reaction burst preserves all 44 conjuncts of `EndpointTraceUntimed` WITHOUT
requiring `NoPendingEndpointObligations` on the intermediate burst prefix.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcReactTrace

variable {Message : Type}

/-! ## `reactionEnd` monotonicity and non-reaction barrier lemmas -/

theorem length_takeWhile_le_of_false {α : Type} (p : α → Bool) (l : List α)
    {k : Nat} {x : α} (hk : l[k]? = some x) (hx : p x = false) :
    (l.takeWhile p).length ≤ k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp [List.takeWhile, hx]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      simp only [List.takeWhile]
      cases p a
      · simp
      · simp only [List.length_cons]
        have := ih hk
        omega

theorem reactionEnd_le_of_nonReaction {tr : List (Entry Message)} {i j : Nat} {e : Entry Message}
    (hij : i < j) (hj : tr[j]? = some e) (hnr : e.isReaction = false) :
    reactionEnd tr i ≤ j := by
  unfold reactionEnd
  dsimp only
  have hdrop : (tr.drop (i + 1))[j - (i + 1)]? = some e := by
    rw [List.getElem?_drop]
    have hidx : i + 1 + (j - (i + 1)) = j := by omega
    rw [hidx]; exact hj
  have hle := length_takeWhile_le_of_false Entry.isReaction (tr.drop (i + 1)) hdrop hnr
  omega

theorem reactionEnd_mono_reaction {tr : List (Entry Message)} {e : Entry Message}
    {j : Nat} (hj : j < tr.length) (hr : e.isReaction = true) :
    reactionEnd tr j ≤ reactionEnd (tr ++ [e]) j := by
  unfold reactionEnd
  dsimp only
  have hdrop : (tr ++ [e]).drop (j + 1) = tr.drop (j + 1) ++ [e] :=
    List.drop_append_of_le_length (by omega)
  rw [hdrop]
  have hle := length_takeWhile_le_len Entry.isReaction (tr.drop (j + 1))
  by_cases hlt : ((tr.drop (j + 1)).takeWhile Entry.isReaction).length < (tr.drop (j + 1)).length
  · rw [takeWhile_append_of_all_false Entry.isReaction _ e hlt]
  · have heq : ((tr.drop (j + 1)).takeWhile Entry.isReaction).length = (tr.drop (j + 1)).length := by omega
    rw [takeWhile_append_of_all_true Entry.isReaction _ e heq hr,
      List.length_append, List.length_singleton]
    omega

theorem reactionEnd_snoc_reaction_eq_or_end {tr : List (Entry Message)} {e : Entry Message}
    {j : Nat} (hj : j < tr.length) (hr : e.isReaction = true) :
    (reactionEnd tr j < tr.length ∧ reactionEnd (tr ++ [e]) j = reactionEnd tr j) ∨
    (reactionEnd tr j = tr.length ∧ reactionEnd (tr ++ [e]) j = tr.length + 1) := by
  have hle := reactionEnd_le_length tr j hj
  by_cases hlt : reactionEnd tr j < tr.length
  · exact Or.inl ⟨hlt, reactionEnd_snoc_reaction_of_lt hj hlt⟩
  · have heq : reactionEnd tr j = tr.length := by omega
    refine Or.inr ⟨heq, ?_⟩
    unfold reactionEnd at heq ⊢
    dsimp only at heq ⊢
    have hdrop : (tr ++ [e]).drop (j + 1) = tr.drop (j + 1) ++ [e] :=
      List.drop_append_of_le_length (by omega)
    rw [hdrop]
    have htw : ((tr.drop (j + 1)).takeWhile Entry.isReaction).length = (tr.drop (j + 1)).length := by
      rw [List.length_drop]; omega
    rw [takeWhile_append_of_all_true Entry.isReaction _ e htw hr,
      List.length_append, List.length_singleton, List.length_drop]
    omega

/-! ## Helper inequality lemmas for `IsNonWireReactEntry` -/

private theorem nwr_ne_sent {e : Entry Message} (he : IsNonWireReactEntry e) (s : Tx) (n : SendMore) :
    e ≠ .sent s n := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

private theorem nwr_ne_received {e : Entry Message} (he : IsNonWireReactEntry e) (x : Rx) (m : RecvMore) :
    e ≠ .received x m := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

private theorem nwr_ne_timer {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) :
    e ≠ .timerExpired t := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

private theorem nwr_ne_wire {e : Entry Message} (he : IsNonWireReactEntry e) (ev : Event) :
    e ≠ .wire ev := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

private theorem nwr_ne_icmp {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) (ic : IcmpError Message) :
    e ≠ .icmp t ic := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

private theorem nwr_ne_loss {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) (y : UInt32) :
    e ≠ .lossDetected t y := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

private theorem nwr_ne_user {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) (c : UserCall) :
    e ≠ .user t c := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

private theorem nwr_ne_refused {e : Entry Message} (he : IsNonWireReactEntry e)
    (t : Nat) (c : UserCall) (err : CallError) :
    e ≠ .refused t c err := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

/-! ## Master preservation lemma for `.rtt`, `.congestion`, and `.report` -/

/-- Appending any `IsNonWireReactEntry` (`e = .rtt`, `.congestion`, or `.report`)
to a valid endpoint trace preserves all 44 conjuncts of `EndpointTraceUntimed`
WITHOUT requiring `NoPendingEndpointObligations` on the open reaction burst! -/
theorem endpointTraceUntimed_snoc_nonWireReact {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {e : Entry Message}
    (he : IsNonWireReactEntry e)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (htime : ∀ y ∈ tr, y.time ≤ e.time)
    -- No unfulfilled `i + 1 < tr.length` boundary obligations sitting at the tail of `tr`:
    (hclose_tail : ∀ i, i + 1 = tr.length →
      (∀ x m, tr[i]? = some (.received x m) → x.d.action = .reset →
        ∃ t, e = .report t (resetReport a (proj (tr.take i)))) ∧
      (∀ t c, tr[i]? = some (.wire (.closed t c)) → (c = .finished ∨ c = .timeWaitDone) →
        ∃ t', e = .report t' .closedNormally))
    (hicmp_tail : ∀ i t ic, i + 1 = tr.length → tr[i]? = some (.icmp t ic) →
      ic.soft = true → ic.seqInFlight a (proj (tr.take i)) = true →
      reportsOn cfg (tr.take i) = true →
      ∃ t', e = .report t' (.icmp ic.ipv6 ic.type ic.code))
    (hr2_tail : ∀ i t, i + 1 = tr.length → tr[i]? = some (.timerExpired t) →
      ∀ y, earliestOutstanding a (proj (tr.take i)) = some y →
      ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 →
      r2ReachedAtTimeout a (tr.take i) y t r2 = true →
      probesAnswered a (proj (tr.take i)) = false → False)
    (hcloseCall_tail : ∀ i t, tr[i]? = some (.user t .close) →
      connectionLive a (tr.take i) reopened = true →
      (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
      i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length))
    (huserTo_tail : ∀ i t, tr[i]? = some (.timerExpired t) →
      userTimeoutExpiredAt a (tr.take i) t = true → i + 2 < tr.length)
    (huserTo_close_tail : ∀ i t, i + 1 = tr.length → tr[i]? = some (.wire (.closed t .timeout)) →
      userTimeoutExpiredAt a (tr.take i) t = true →
      ∃ t', e = .report t' .userTimeout)
    -- Entry-specific single-step obligations:
    (hrtt_new : ∀ t r, e = .rtt t r →
      ∃ j x m, j < tr.length ∧ lastTrigger tr = some (j, .received x m) ∧
        !(tr.drop (j + 1)).any Entry.isRtt = true ∧
        let p := proj (tr.take j)
        acksNew a p x = true ∧
        ((∃ i s n, i < j ∧ tr[i]? = some (.sent s n) ∧ streamSend a (proj (tr.take i)) s.seg = true ∧
          (∃ y, occupies s.seg y = true ∧ outstanding (sndState a p) y = true ∧
            lt32 y (sndState a (p ++ [.received x])).una = true) ∧
          r = x.t - s.t ∧ sentOnce a (tr.take j) i s) ∨
         (tsOkNow a p = true ∧ ∃ i s n, i < j ∧ tr[i]? = some (.sent s n) ∧
           r = x.t - s.t ∧ ∃ q ∈ x.seg.tsValues, ∃ v ∈ s.seg.tsValues, q.2 = v.1)))
    (hcong_new : ∀ t c, e = .congestion t c →
      CongestionStepOk a tr (congestionNow tr) c ∧
      c.smss ≤ sendMssNow net.version a (proj tr))
    (hcong_ca : ∀ t c, e = .congestion t c →
      ∀ i j s n x m, i < j → j < tr.length → tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
      reactionEnd tr j = tr.length →
      streamSend a (proj (tr.take i)) s.seg = true →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr.take j))) y = true ∧
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
      (((List.range (tr.length + 1)).filter (fun k => decide (i < k ∧ k ≤ tr.length))).map fun k =>
        match (tr ++ [e])[k]?, congestionNow ((tr ++ [e]).take k) with
        | some (Entry.congestion _ c0), some pc =>
          if cubicOn ((tr ++ [e]).take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a ((tr ++ [e]).take k) = true then c0.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr ++ [e]) i tr.length)
    (hcong_lrec4 : ∀ t c, e = .congestion t c →
      ∀ i x m, i < tr.length → tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
      reactionEnd tr i < tr.length →
      cubicOn tr = false →
      (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
        (match e' with | .lossDetected _ _ | .timerExpired _ => False | _ => True)) →
      ∀ pc, congestionNow tr = some pc → c.cwnd ≤ pc.cwnd + c.smss)
    (hcong_lrec5 : ∀ t c, e = .congestion t c →
      ∀ i j s n x m, i < tr.length → tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
      ∀ i', i < i' → i' < j → j < tr.length → tr[i']? = some (.sent s n) →
      streamSend a (proj (tr.take i')) s.seg = true →
      ∀ x' m', tr[j]? = some (.received x' m') →
      reactionEnd tr j = tr.length →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr.take j))) y = true ∧
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
      (∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
        (match e' with | .lossDetected _ _ | .timerExpired _ => False | _ => True)) →
      (((List.range (tr.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ tr.length))).map fun k =>
        match (tr ++ [e])[k]?, congestionNow ((tr ++ [e]).take k) with
        | some (Entry.congestion _ c0), some pc => if cubicOn ((tr ++ [e]).take k) = false then c0.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr ++ [e]) i' tr.length)
    (hicmp_rep : ∀ t ipv6 typ code, e = .report t (.icmp ipv6 typ code) →
      ¬ (ipv6 = false ∧ typ = 4))
    (hrep_sound : ∀ t r, e = .report t r →
      match r with
      | .closedNormally =>
        ∃ j tc c, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.wire (.closed tc c)) ∧
          (c = .finished ∨ c = .timeWaitDone)
      | .aborted =>
        (∃ j x m, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.received x m) ∧ x.d.action = .reset) ∨
        (∃ j tc, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.wire (.closed tc .abort))) ∨
        (∃ j tc, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.wire (.closed tc .timeout))) ∨
        (∃ j tu, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.user tu .abort)) ∨
        (∃ j trc, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.reclaimed trc))
      | .refused =>
        ∃ j x m, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.received x m) ∧
          x.d.action = .reset ∧ phase a (proj (tr.take j)) = .synReceived
      | .closing =>
        ∃ j tu, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.user tu .close) ∧
          (phase a (proj (tr.take j)) = .start ∨ phase a (proj (tr.take j)) = .synSent) ∧
          0 < queued a (tr.take j)
      | .urgent n =>
        ∃ j x m, j < tr.length ∧ tr.length < reactionEnd (tr ++ [e]) j ∧ tr[j]? = some (.received x m) ∧
          x.d.action = .process ∧
          let p := proj (tr.take j)
          established a (p ++ [.received x]) = true ∧ (peerFinSeq a p).isNone = true ∧
          let consumed := (receivedStream (tr.take j)).length
          ∃ uOff, rxUrgentOffset a p x = some uOff ∧ consumed < uOff ∧
            (match rcvUpOffset a p with
             | none => true
             | some v => decide (v ≤ consumed) || decide (v < uOff)) = true ∧
            n = uOff - consumed
      | .icmp ipv6 typ code =>
        ∃ j ti ic, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.icmp ti ic) ∧
          ic.ipv6 = ipv6 ∧ ic.type = typ ∧ ic.code = code ∧
          ic.sourceQuench = false ∧ ic.seqInFlight a (proj (tr.take j)) = true
      | .excessiveRetransmission =>
        ∃ y, outstanding (sndState a (proj tr)) y = true ∧
          reached a tr y t (thresholds cfg a tr y).1 = true ∧
          probesAnswered a (proj tr) = false
      | .userTimeout =>
        (∃ j te, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.timerExpired te) ∧
          userTimeoutExpiredAt a (tr.take j) te = true) ∨
        (∃ j tc, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.wire (.closed tc .timeout)) ∧
          userTimeoutExpiredAt a (tr.take j) tc = true)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [e]) reopened := by
  have hproj : proj (tr ++ [e]) = proj tr := proj_snoc_none tr e (isNonWireReact_event?_none he)
  have hreact : e.isReaction = true := isNonWireReact_isReaction he
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsNew, hValid,
     hRttClear, hRetrans, hTimeoutResend, hRttSamples, hRttPerRtt,
     hR1, hR2, hTimeoutClose, hKeepAlive,
     hCongRec, hCaPerRtt, hCwndBound, hEceTimer, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWndUpd,
     hUserState, hOpen, hPush, hIcmp, hIpFields, hLossRec, hLocalAddr, hRetRoute,
     hSendData, hSendAfterClose, hFinAfterClose, hAbortCall, hRecvData,
     hAbortClose, hRefused, hCloseCall, hLossDet, hSynReq, hUserTimeout, hRepSound, hTsOffer⟩
  refine ⟨?_, ?_, hCfgV, hTsNew, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. ShapeOk
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hShape x hx
    · simp only [List.mem_singleton] at hx; subst hx
      rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 2. EntryTimesOk
  · intro i j hij x y hi hj
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hltj] at hj
      exact hTimes i j hij x y hi hj
    · by_cases heqj : j = tr.length
      · subst heqj
        simp at hj; subst hj
        rw [getElem?_snoc_lt hij] at hi
        exact htime x (List.mem_of_getElem? hi)
      · have : (tr ++ [e]).length ≤ j := by simp; omega
        rw [List.getElem?_eq_none this] at hj; cases hj
  -- 5. ValidTraceUntimed
  · rw [hproj]; exact hValid
  -- 6. RttClearOk
  · unfold RttClearOk; rw [forall_snoc]; refine ⟨hRttClear, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 7. RetransmitTimingOk
  · unfold RetransmitTimingOk; rw [forall_snoc]; refine ⟨hRetrans, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 8. TimeoutResendOk
  · intro i j t hij hi hout
    dsimp only
    intro x m hj hsack hmid hltuna hdata hret z hz
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hout hsack hltuna
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hltuna hret hz
    have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = [] := by
      intro k hk1 hk2 r m' hk hact
      exact hmid k hk1 hk2 r m' (by rw [getElem?_snoc_lt (by omega)]; exact hk) hact
    obtain ⟨k, y, n, hk1, hk2, hk, hss, hocc⟩ :=
      hTimeoutResend i j t hij hi hout x m hj' hsack hmid' hltuna hdata hret z hz
    exact ⟨k, y, n, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
      by rw [take_snoc_of_le (by omega)]; exact hss, hocc⟩
  -- 9. RttSamplesOk
  · intro k t r hk
    by_cases hltk : k < tr.length
    · rw [getElem?_snoc_lt hltk] at hk
      obtain ⟨j, x, m, hjk, htrig, hno, hacks, hdisj⟩ := hRttSamples k t r hk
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
    · by_cases heqk : k = tr.length
      · subst heqk; simp at hk
        obtain ⟨j, x, m, hjk, htrig, hno, hacks, evidence⟩ := hrtt_new t r hk
        refine ⟨j, x, m, hjk, ?_, ?_, ?_, ?_⟩
        · rw [take_snoc_of_le (Nat.le_refl _), List.take_length]; exact htrig
        · rw [take_snoc_of_le (Nat.le_refl _), List.take_length]; exact hno
        · rw [take_snoc_of_le (Nat.le_of_lt hjk)]; exact hacks
        · rcases evidence with ⟨i, s, n, hij, hi, hss, hocc, hdt, hso⟩ |
              ⟨hts, i, s, n, hij, hi, hdt, hech⟩
          · left
            refine ⟨i, s, n, hij, by rw [getElem?_snoc_lt (by omega)]; exact hi,
              by rw [take_snoc_of_le (by omega)]; exact hss,
              by rw [take_snoc_of_le (Nat.le_of_lt hjk)]; exact hocc,
              hdt, by rw [take_snoc_of_le (Nat.le_of_lt hjk)]; exact hso⟩
          · right
            exact ⟨by rw [take_snoc_of_le (Nat.le_of_lt hjk)]; exact hts,
              i, s, n, hij, by rw [getElem?_snoc_lt (by omega)]; exact hi, hdt, hech⟩
      · have : (tr ++ [e]).length ≤ k := by simp; omega
        rw [List.getElem?_eq_none this] at hk; cases hk
  -- 10. RttPerRttOk (discharged cleanly via reactionEnd_snoc_reaction_lt!)
  · intro i j s n x m hij hre hi hj hss hso hocc hno_ret
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_received he x m)
    obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hltj hreact hre
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso
    have hno_ret' : tsOkNow a (proj (tr.take j)) = false →
        (∀ i' s' n', i' < j → tr[i']? = some (.sent s' n') →
          streamSend a (proj (tr.take i')) s'.seg = true →
          (∃ y', occupies s'.seg y' = true ∧
            outstanding (sndState a (proj (tr.take j))) y' = true ∧
            lt32 y' (sndState a (proj (tr.take (j + 1)))).una = true) →
          sentOnce a (tr.take j) i' s') ∧
        (∀ k e', i < k → k < j → tr[k]? = some e' →
          match e' with
          | .lossDetected _ _ | .timerExpired _ => False
          | .sent z _ => ∀ y', retransmits a (proj (tr.take k)) z.seg y' = false
          | _ => True) := by
      intro hts
      obtain ⟨h1, h2⟩ := hno_ret (by rw [take_snoc_of_le (Nat.le_of_lt hltj)]; exact hts)
      refine ⟨fun i' s' n' hi'j hi' hss' hocc' => ?_, fun k e' hk1 hk2 hk => ?_⟩
      · have hso' := h1 i' s' n' hi'j (by rw [getElem?_snoc_lt (by omega)]; exact hi')
          (by rw [take_snoc_of_le (by omega)]; exact hss')
          (by rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)]; exact hocc')
        rwa [take_snoc_of_le (Nat.le_of_lt hltj)] at hso'
      · have hm := h2 k e' hk1 hk2 (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        cases e' with
        | sent z _ =>
          intro y'; have := hm y'; rwa [take_snoc_of_le (by omega)] at this
        | _ => exact hm
    obtain ⟨k, hik, hkre, t, r, hk⟩ := hRttPerRtt i j s n x m hij hre_lt hi hj' hss hso hocc hno_ret'
    exact ⟨k, hik, by rw [hre_eq]; exact hkre, t, r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  -- 11. R1Ok
  · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he z n)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss1
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss2 hreach hpa ⊢
    have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
        streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false := by
      intro k hk1 hk2 w o hk hssk
      exact hmid k hk1 hk2 w o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        (by rw [take_snoc_of_le (by omega)]; exact hssk)
    obtain ⟨⟨k1, t1, hk1a, hk1b, hk1⟩, hrep⟩ := hR1 i j x m z n y hij hi hj' hss1 hocc1 hss2 hocc2 hreach hpa hmid'
    refine ⟨⟨k1, t1, hk1a, hk1b, by rw [getElem?_snoc_lt (by omega)]; exact hk1⟩, fun hron => ?_⟩
    obtain ⟨k2, t2, hk2a, hk2b, hk2⟩ := hrep hron
    have hltk2 : k2 < tr.length := Nat.lt_trans hk2a.1 hltj
    have hss_snoc : sameStall a (tr ++ [e]) y k2 j := by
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
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he z n)
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss hout hr2 ⊢
      exact hR2.1 j z n hj' hss y hocc hout r2 hr2
    · intro i t hi _ y hy r2 hr2 hreach hpa
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_timer he t)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hy hr2 hreach hpa
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t', hresp, hk⟩ := hR2.2 i t hi' hi1 y hy r2 hr2 hreach hpa
        have hltk : k < tr.length := by
          rcases hk with hk | ⟨_, _, hk⟩ <;> exact (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp, ?_⟩
        rcases hk with hk | ⟨hp, hpo, hk⟩
        · exact Or.inl (by rw [getElem?_snoc_lt hltk]; exact hk)
        · exact Or.inr ⟨by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hp,
            by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hpo,
            by rw [getElem?_snoc_lt hltk]; exact hk⟩
      · exact False.elim (hr2_tail i t (by omega) hi' y hy r2 hr2 hreach hpa)
  -- 13. TimeoutCloseOk
  · intro i t cause hcause hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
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
  · unfold KeepAliveOk; rw [forall_snoc]; refine ⟨hKeepAlive, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 15. CongestionRecordsOk
  · unfold CongestionRecordsOk; refine ⟨?_, ?_, ?_⟩
    · rw [forall_snoc]; refine ⟨hCongRec.1, ?_⟩
      rcases he with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rep, rfl⟩
      · trivial
      · exact hcong_new t c rfl
      · trivial
    · intro i t hi hest hcn hout j x m hij hj hss hdata
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hcn hout ⊢
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
      obtain ⟨k, t', c, hk1, hk2, hk, hcw, hss2⟩ := hCongRec.2.1 i t hi hest hcn hout j x m hij hj' hss hdata
      exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hcw, hss2⟩
    · intro i x m hi hacks hrec hep pc hpc j s n hij hj hss hdata
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hacks hrec hep hpc
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
      obtain ⟨k, t', c, hk1, hk2, hk, hcw⟩ := hCongRec.2.2 i x m hi hacks hrec hep pc hpc j s n hij hj' hss hdata
      exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hcw⟩
  -- 16. CaPerRttOk
  · intro i j s n x m hij hi hj hss hocc
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_received he x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    dsimp only
    rcases reactionEnd_snoc_reaction_eq_or_end hltj hreact with ⟨hre_lt, hre_eq⟩ | ⟨hre_end, hre_succ⟩
    · have hre_pos : 0 < reactionEnd tr j := Nat.lt_of_le_of_lt (Nat.zero_le _) (reactionEnd_gt tr j)
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by omega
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
    · rw [hre_succ]
      have hsub : tr.length + 1 - 1 = tr.length := by omega
      rw [hsub, List.length_append, List.length_singleton]
      rcases he with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rep, rfl⟩
      · have hbase := hCaPerRtt i j s n x m hij hi hj' hss hocc
        rw [hre_end] at hbase
        have hmax_eq : maxSmssInRange (tr ++ [Entry.rtt t r]) i tr.length = maxSmssInRange tr i (tr.length - 1) := by
          unfold maxSmssInRange
          rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
          simp only [List.filter_cons, List.filter_nil, hlti, Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil]
          congr 1
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]
          apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1]
        rw [hmax_eq]
        refine Nat.le_trans (Nat.le_of_eq ?_) hbase
        rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
        simp only [List.filter_cons, List.filter_nil, hlti, Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero]
        have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rw [hflt_eq]; congr 1
        apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
        rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
      · exact hcong_ca t c rfl i j s n x m hij hltj hi hj' hre_end hss hocc
      · have hbase := hCaPerRtt i j s n x m hij hi hj' hss hocc
        rw [hre_end] at hbase
        have hmax_eq : maxSmssInRange (tr ++ [Entry.report t rep]) i tr.length = maxSmssInRange tr i (tr.length - 1) := by
          unfold maxSmssInRange
          rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
          simp only [List.filter_cons, List.filter_nil, hlti, Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil]
          congr 1
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]
          apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1]
        rw [hmax_eq]
        refine Nat.le_trans (Nat.le_of_eq ?_) hbase
        rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
        simp only [List.filter_cons, List.filter_nil, hlti, Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero]
        have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rw [hflt_eq]; congr 1
        apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
        rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
  -- 17. CwndBoundOk
  · unfold CwndBoundOk; rw [forall_snoc]; refine ⟨hCwndBound, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 18. EceTimerOk (non-reaction barrier: sent/timerExpired at j > i forces reactionEnd tr i ≤ j < tr.length!)
  · refine ⟨?_, ?_⟩
    · intro i x m hi hact hece hecn hred c hcn hcw j s n hij hj hnew
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew
      obtain ⟨k, t, hk1, hk2, hk, hdt⟩ := hEceTimer.1 i x m hi hact hece hecn hred c hcn hcw j s n hij hj' hnew
      have hre_le_j : reactionEnd tr i ≤ j := reactionEnd_le_of_nonReaction hij hj' rfl
      refine ⟨k, t, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, ?_⟩
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_reaction_of_lt hlti (by omega), take_snoc_of_le (by omega)]
      exact hdt
    · intro i x m hi hact hece hecn hred c hcn hcw k t hik hk hno
      obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (nwr_ne_timer he t)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      have hno' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True) := by
        intro j hj1 hj2 e' hj
        exact hno j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
      have hdt := hEceTimer.2 i x m hi hact hece hecn hred c hcn hcw k t hik hk' hno'
      have hre_le_k : reactionEnd tr i ≤ k := reactionEnd_le_of_nonReaction hik hk' rfl
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_reaction_of_lt hlti (by omega), take_snoc_of_le (by omega)]
      exact hdt
  -- 19. EcnResponseOk
  · intro i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hdata
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he s n)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hcn hred ⊢
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
    obtain ⟨k, t', c, hk1, hk2, hk, hss2, hcw2⟩ :=
      hEcnResp i x m pc hi hact hece hest hecn hcn hred j s n hij hj' hss hdata
    exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hss2, hcw2⟩
  -- 20. CwndReducedOk
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t c pc hi hcn hltcw hndef hect j x m hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcn hndef hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.1 i t c pc hi hcn hltcw hndef hect j x m hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t hi hest hect j x m hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.2.1 i t hi hest hect j x m hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hect hcn hred
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ :=
        hCwndRed.2.2.1 i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
      obtain ⟨j, hji, hmid, hwhy⟩ := hCwndRed.2.2.2 i t hi'
      refine ⟨j, hji, ?_, ?_⟩
      · intro k hk1 hk2 t' hk
        rw [getElem?_snoc_lt (by omega)] at hk
        exact hmid k hk1 hk2 t' hk
      · rcases hwhy with ⟨t', c, pc, hj, hcn, hcw, hndef⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, hact, hece, hecn, hred⟩
        · exact Or.inl ⟨t', c, pc, by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [take_snoc_of_le (by omega)]; exact hcn, hcw,
            by rw [take_snoc_of_le (by omega)]; exact hndef⟩
        · exact Or.inr (Or.inl ⟨t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rw [getElem?_snoc_lt (by omega)]; exact hj, hact, hece,
            by rw [take_snoc_of_le (by omega)]; exact hecn,
            by rw [take_snoc_of_le (by omega)]; exact hred⟩))
  -- 21. CloseReportOk
  · intro i hi_lt
    have hlti : i < tr.length := by simp at hi_lt; omega
    refine ⟨?_, ?_⟩
    · intro x m hi hact
      rw [getElem?_snoc_lt hlti] at hi
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t, hresp, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t, by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk, take_snoc_of_le (Nat.le_of_lt hlti)]; exact hk⟩
      · obtain ⟨t, he_eq⟩ := (hclose_tail i (by omega)).1 x m hi hact
        refine ⟨i + 1, t, inResponse_next _ i, ?_⟩
        have : i + 1 = tr.length := by omega
        rw [this, he_eq, take_snoc_of_le (Nat.le_of_lt hlti)]; simp
    · intro t c hi hc
      rw [getElem?_snoc_lt hlti] at hi
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t', hresp, hk⟩ := (hCloseRep i hi1).2 t c hi hc
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
      · obtain ⟨t', he_eq⟩ := (hclose_tail i (by omega)).2 t c hi hc
        refine ⟨i + 1, t', inResponse_next _ i, ?_⟩
        have : i + 1 = tr.length := by omega
        rw [this, he_eq]; simp
  -- 22. UrgentReportOk (discharged cleanly via reactionEnd_snoc_reaction_lt!)
  · intro i x m hi hre hact
    dsimp only
    intro hest hfin uOff hu hu_lt hup
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_received he x m)
    obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hfin hu hu_lt hup ⊢
    obtain ⟨k, t, n, hik, hkre, hk, hn⟩ := hUrgRep i x m hi' hre_lt hact hest hfin uOff hu hu_lt hup
    exact ⟨k, t, n, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
  -- 23. SendUrgentOk
  · unfold SendUrgentOk; rw [forall_snoc]; refine ⟨hSendUrg, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 24. WindowUpdateBackedOk
  · intro i x m hi
    dsimp only
    intro hba hwu hall j t n hji hj hack hnsyn hnrst hmid
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_sent he x m)
    rw [getElem?_snoc_lt (by omega)] at hj
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hba hwu hall ⊢
    rw [take_snoc_of_le (by omega)]
    have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) := by
      intro k hk1 hk2 y o hk
      exact hmid k hk1 hk2 y o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
    exact hWndUpd i x m hi' hba hwu hall j t n hji hj hack hnsyn hnrst hmid'
  -- 25. UserCallsStateOk
  · unfold UserCallsStateOk; rw [forall_snoc]; refine ⟨hUserState, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 26. OpenOk
  · refine ⟨?_, ?_⟩
    · intro i t c hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_user he t c)
      obtain ⟨ha, hb, hc⟩ := hOpen.1 i t c hi'
      refine ⟨?_, ?_, hc⟩
      · intro l hl
        obtain ⟨hnl, hs, hr⟩ := ha l hl
        refine ⟨hnl, ?_, ?_⟩
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hs x m hmem
          · simp only [List.mem_singleton] at hmem
            exact absurd hmem.symm (nwr_ne_sent he x m)
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hr x m hmem
          · simp only [List.mem_singleton] at hmem
            exact absurd hmem.symm (nwr_ne_received he x m)
      · intro b r hc0 hb0 hrem j x m hij hj hsyn hnosyn
        obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
        have hnosyn' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
            y.seg.header.flags.syn = false := by
          intro k hk1 hk2 y n hk
          exact hnosyn k hk1 hk2 y n (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        obtain ⟨k, s, addr, hk1, hk2, hk, haddr⟩ := hb b r hc0 hb0 hrem j x m hij hj' hsyn hnosyn'
        exact ⟨k, s, addr, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
          fun n hn => haddr n (by rw [getElem?_snoc_lt hltj] at hn; exact hn)⟩
    · intro i t c err hi l b r hc0 hinv j x m hij hj hsyn
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      obtain ⟨k, t', l', b', r', hkj, hk⟩ := hOpen.2 i t c err hi l b r hc0 hinv j x m hij hj' hsyn
      exact ⟨k, t', l', b', r', hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  -- 27. PushOk
  · unfold PushOk; intro hpf; rw [forall_snoc]; refine ⟨hPush hpf, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 28. IcmpOk
  · refine ⟨?_, ?_⟩
    · intro i t c hi
      by_cases hlti : i < tr.length
      · rw [getElem?_snoc_lt hlti] at hi
        exact hIcmp.1 i t c hi
      · by_cases heqi : i = tr.length
        · subst heqi; simp at hi
          exact hicmp_rep t false 4 c hi ⟨rfl, rfl⟩
        · have : (tr ++ [e]).length ≤ i := by simp; omega
          rw [List.getElem?_eq_none this] at hi; cases hi
    · intro i t ic hi _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_icmp he t ic)
      refine ⟨?_, ?_⟩
      · intro hsoft hfl hrep
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hfl hrep
        by_cases hi1 : i + 1 < tr.length
        · obtain ⟨t', ht'⟩ := (hIcmp.2 i t ic hi' hi1).1 hsoft hfl hrep
          exact ⟨t', by rw [getElem?_snoc_lt hi1]; exact ht'⟩
        · obtain ⟨t', he_eq⟩ := hicmp_tail i t ic (by omega) hi' hsoft hfl hrep
          refine ⟨t', ?_⟩
          have : i + 1 = tr.length := by omega
          rw [this, he_eq]; simp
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
          · intro x m hk hrst
            rw [getElem?_snoc_lt hltk] at hk
            rw [take_snoc_of_le (Nat.le_of_lt hltk)]
            exact hs1 x m hk hrst
          · intro t' hk
            rw [getElem?_snoc_lt hltk] at hk
            exact hs2 t' hk
        · by_cases heqk : k = tr.length
          · subst heqk
            refine ⟨fun x m hk _ => (by simp at hk; exact absurd hk (nwr_ne_sent he x m)),
              fun t' hk => (by simp at hk; exact absurd hk (nwr_ne_wire he _))⟩
          · have hge : (tr ++ [e]).length ≤ k := by simp; omega
            refine ⟨fun x m hk _ => (by rw [List.getElem?_eq_none hge] at hk; cases hk),
              fun t' hk => (by rw [List.getElem?_eq_none hge] at hk; cases hk)⟩
  -- 29. IpFieldsOk
  · unfold IpFieldsOk; rw [forall_snoc]; refine ⟨hIpFields, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 30. LossRecoveryOk
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t y hi hre hep
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_loss he t y)
      obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hep ⊢
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hLossRec.1 i t y hi' hre_lt hep
      exact ⟨k, t', c, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · intro i j s n x m ep hij hi hj hss hep hocc
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_received he x m)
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
    · intro i x m hi hrep hre
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_received he x m)
      obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      obtain ⟨k, t, c, hik, hkre, hk, hc⟩ := hLossRec.2.2.1 i x m hi' hrep hre_lt
      exact ⟨k, t, c, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · intro i x m hi hrep k t c hrek hk hcub hmid pc hpc
      by_cases hltk : k < tr.length
      · rw [getElem?_snoc_lt hltk] at hk
        have hlti : i < tr.length := by have := reactionEnd_gt (tr ++ [e]) i; omega
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
        have hre_lt : reactionEnd (tr ++ [e]) i < (tr ++ [e]).length := by simp; omega
        obtain ⟨hre_eq, _⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre_lt
        rw [hre_eq] at hrek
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
            exact hm (by rw [hre_eq]; exact hle) pc' (by rw [take_snoc_of_le (by omega)]; exact hpc')
          | _ => exact hm
        exact hLossRec.2.2.2.1 i x m hi hrep k t c hrek hk hcub hmid' pc hpc
      · by_cases heqk : k = tr.length
        · subst heqk; simp at hk
          have hlti : i < tr.length := by have := reactionEnd_gt (tr ++ [e]) i; omega
          rw [getElem?_snoc_lt hlti] at hi
          rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
          rw [take_snoc_of_le (Nat.le_refl _), List.take_length] at hcub hpc
          have hre_lt : reactionEnd (tr ++ [e]) i < (tr ++ [e]).length := by simp; omega
          obtain ⟨_, hre_lt_tr⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre_lt
          have hmid' : ∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
              (match e' with | .lossDetected _ _ | .timerExpired _ => False | _ => True) := by
            intro j hj1 hj2 e' hj
            have hm := hmid j hj1 hj2 e' (by rw [getElem?_snoc_lt hj2]; exact hj)
            cases e' <;> first | exact hm | trivial
          exact hcong_lrec4 t c hk i x m hlti hi hrep hre_lt_tr hcub hmid' pc hpc
        · have : (tr ++ [e]).length ≤ k := by simp; omega
          rw [List.getElem?_eq_none this] at hk; cases hk
    · intro i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hocc
      dsimp only
      intro hmid
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_received he x' m')
      have hlti : i < tr.length := by omega
      have hlti' : i' < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [getElem?_snoc_lt hlti'] at hi'
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      rw [take_snoc_of_le (Nat.le_of_lt hlti')] at hss
      rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
      rcases reactionEnd_snoc_reaction_eq_or_end hltj hreact with ⟨hre_lt, hre_eq⟩ | ⟨hre_end, hre_succ⟩
      · have hre_pos : 0 < reactionEnd tr j := Nat.lt_of_le_of_lt (Nat.zero_le _) (reactionEnd_gt tr j)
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
            have hre_i_eq : reactionEnd (tr ++ [e]) i = reactionEnd tr i :=
              reactionEnd_snoc_reaction_of_lt hlti (by omega)
            exact hm (by rw [hre_i_eq]; exact hle) pc' (by rw [take_snoc_of_le (by omega)]; exact hpc')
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
      · rw [hre_succ] at hmid ⊢
        have hsub : tr.length + 1 - 1 = tr.length := by omega
        rw [hsub] at hmid ⊢
        have hmid_full : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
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
            have hre_i_eq : reactionEnd (tr ++ [e]) i = reactionEnd tr i :=
              reactionEnd_snoc_reaction_of_lt hlti (by omega)
            exact hm (by rw [hre_i_eq]; exact hle) pc' (by rw [take_snoc_of_le (Nat.le_of_lt hk2)]; exact hpc')
          | _ => exact hm
        have hmid' : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
            (match e' with | .lossDetected _ _ | .timerExpired _ => False | _ => True) := by
          intro k hk1 hk2 e' hk
          have hm := hmid_full k hk1 hk2 e' hk
          cases e' <;> first | exact hm | trivial
        rw [List.length_append, List.length_singleton]
        rcases he with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rep, rfl⟩
        · have hbase := hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc
            (fun k hk1 hk2 e' hk => by rw [hre_end] at hk2; exact hmid_full k hk1 (by omega) e' hk)
          rw [hre_end] at hbase
          have hmax_eq : maxSmssInRange (tr ++ [Entry.rtt t r]) i' tr.length = maxSmssInRange tr i' (tr.length - 1) := by
            unfold maxSmssInRange
            rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
            simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
              ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil]
            congr 1
            have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
                (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
              apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
              have h1 : k ≤ tr.length := Nat.le_of_lt hk
              have h2 : k ≤ tr.length - 1 := by omega
              simp [h1, h2]
            rw [hflt_eq]
            apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
            rw [getElem?_snoc_lt hk.1]
          rw [hmax_eq]
          refine Nat.le_trans (Nat.le_of_eq ?_) hbase
          rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
          simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero]
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]; congr 1
          apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
        · exact hcong_lrec5 t c rfl i j s n x m hlti hi hrep i' hii' hi'j hltj hi' hss x' m' hj' hre_end hocc hmid'
        · have hbase := hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc
            (fun k hk1 hk2 e' hk => by rw [hre_end] at hk2; exact hmid_full k hk1 (by omega) e' hk)
          rw [hre_end] at hbase
          have hmax_eq : maxSmssInRange (tr ++ [Entry.report t rep]) i' tr.length = maxSmssInRange tr i' (tr.length - 1) := by
            unfold maxSmssInRange
            rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
            simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
              ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil]
            congr 1
            have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
                (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
              apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
              have h1 : k ≤ tr.length := Nat.le_of_lt hk
              have h2 : k ≤ tr.length - 1 := by omega
              simp [h1, h2]
            rw [hflt_eq]
            apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
            rw [getElem?_snoc_lt hk.1]
          rw [hmax_eq]
          refine Nat.le_trans (Nat.le_of_eq ?_) hbase
          rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
          simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero]
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]; congr 1
          apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
    · intro i t y hi hre
      dsimp only
      intro hcond
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_loss he t y)
      obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcond ⊢
      obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := hLossRec.2.2.2.2.2.1 i t y hi' hre_lt hcond
      exact ⟨k, t', c, pc, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk,
        hpc, hcw, hss, hcw2, hss2⟩
    · intro i s n ep r hi hss hep hmin
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_sent he s n)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss hep hmin
      rw [List.length_append, List.length_singleton]
      refine Nat.le_trans (Nat.le_of_eq ?_) (hLossRec.2.2.2.2.2.2 i s n ep r hi' hss hep hmin)
      congr 1
      rw [List.range_succ, List.filter_append]
      simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        (simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.append_nil];
         apply List.filter_congr; intro k hk; rw [List.mem_range] at hk;
         rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk)])
  -- 31. LocalAddressOk
  · intro i j x m hij hj
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
    have hlti : i < tr.length := by omega
    obtain ⟨hs, hr⟩ := hLocalAddr i j x m hij hj'
    exact ⟨fun y n hi => hs y n (by rw [getElem?_snoc_lt hlti] at hi; exact hi),
      fun y n hi => hr y n (by rw [getElem?_snoc_lt hlti] at hi; exact hi)⟩
  -- 32. ReturnRouteFromOptionOk
  · intro x m hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hRetRoute x m hmem
    · simp only [List.mem_singleton] at hmem
      exact absurd hmem.symm (nwr_ne_received he x m)
  -- 33. SendDataOk
  · unfold SendDataOk; rw [forall_snoc]; refine ⟨hSendData, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 34. SendAfterCloseOk
  · unfold SendAfterCloseOk; rw [forall_snoc]; refine ⟨hSendAfterClose, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 35. FinAfterCloseOk
  · unfold FinAfterCloseOk; rw [forall_snoc]; refine ⟨hFinAfterClose, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 36. AbortCallOk
  · unfold AbortCallOk; rw [forall_snoc]; refine ⟨hAbortCall, fun _ => ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 37. ReceiveDataOk
  · unfold ReceiveDataOk; rw [forall_snoc]; refine ⟨hRecvData, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 38. AbortCloseOk
  · intro i t hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
    rw [hproj, take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hAbortClose i t hi' with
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
  · unfold RefusedOk; rw [forall_snoc]; refine ⟨hRefused, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 40. CloseCallOk
  · refine ⟨?_, ?_⟩
    · intro i t hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
      obtain ⟨j, t', hij, hj, hlive⟩ := hCloseCall.1 i t hi'
      exact ⟨j, t', hij, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlive⟩
    · intro i t hi hlive hph
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_user he t .close)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hlive hph ⊢
      obtain ⟨hi1, hi2⟩ := hcloseCall_tail i t hi' hlive hph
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
  · unfold LossDetectedOk; rw [forall_snoc]; refine ⟨hLossDet, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 42. SynRequiresOpenOk
  · unfold SynRequiresOpenOk; rw [forall_snoc]; refine ⟨hSynReq, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  -- 43. UserTimeoutOk
  · refine ⟨?_, ?_⟩
    · intro i t hi hexp
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_timer he t)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      have hi2 := huserTo_tail i t hi' hexp
      obtain ⟨ha, hb⟩ := hUserTimeout.1 i t hi' hexp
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
    · intro i t hi hexp _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t', hk, hresp⟩ := hUserTimeout.2 i t hi' hexp hi1
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
        rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
        · exact Or.inl (by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hri)
        · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hr1,
            by rw [inResponse_snoc_of_le tr e j k (Nat.le_of_lt hltk)]; exact hr2⟩
      · have heq : i + 1 = tr.length := by omega
        obtain ⟨t', he_eq⟩ := huserTo_close_tail i t heq hi' hexp
        refine ⟨tr.length, t', by rw [he_eq]; simp, Or.inl ?_⟩
        rw [← heq]; exact inResponse_next _ i
  -- 44. ReportSoundOk
  · intro i t r hi
    by_cases hlti : i < tr.length
    · rw [getElem?_snoc_lt hlti] at hi
      have hsound := hRepSound i t r hi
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
        have hmono := reactionEnd_mono_reaction (e := e) (by omega : j < tr.length) hreact
        exact ⟨j, x, m, hji, Nat.lt_of_lt_of_le hire hmono,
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
    · by_cases heqi : i = tr.length
      · subst heqi; simp at hi
        have hs := hrep_sound t r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, c, hresp, hj, hc⟩ := hs
          have hji := lt_of_inResponse hresp
          exact ⟨j, tc, c, hresp, by rw [getElem?_snoc_lt hji]; exact hj, hc⟩
        | aborted =>
          rcases hs with ⟨j, x, m, hresp, hj, hact⟩ | ⟨j, tc, hresp, hj⟩ | ⟨j, tc, hresp, hj⟩ |
            ⟨j, tu, hresp, hj⟩ | ⟨j, trc, hresp, hj⟩
          · have hji := lt_of_inResponse hresp
            exact Or.inl ⟨j, x, m, hresp, by rw [getElem?_snoc_lt hji]; exact hj, hact⟩
          · have hji := lt_of_inResponse hresp
            exact Or.inr (Or.inl ⟨j, tc, hresp, by rw [getElem?_snoc_lt hji]; exact hj⟩)
          · have hji := lt_of_inResponse hresp
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, hresp, by rw [getElem?_snoc_lt hji]; exact hj⟩))
          · have hji := lt_of_inResponse hresp
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, hresp, by rw [getElem?_snoc_lt hji]; exact hj⟩)))
          · have hji := lt_of_inResponse hresp
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, hresp, by rw [getElem?_snoc_lt hji]; exact hj⟩)))
        | refused =>
          obtain ⟨j, x, m, hresp, hj, hact, hph⟩ := hs
          have hji := lt_of_inResponse hresp
          exact ⟨j, x, m, hresp,
            by rw [getElem?_snoc_lt hji]; exact hj, hact,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hph⟩
        | closing =>
          obtain ⟨j, tu, hresp, hj, hph, hq⟩ := hs
          have hji := lt_of_inResponse hresp
          exact ⟨j, tu, hresp, by rw [getElem?_snoc_lt hji]; exact hj,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hph,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hq⟩
        | urgent n =>
          obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, hu, hlt, hup, hn⟩ := hs
          exact ⟨j, x, m, hji, hire, by rw [getElem?_snoc_lt hji]; exact hj, hact,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hest,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hfin,
            uOff, by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hu,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hlt,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hup,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hn⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, ti, ic, hresp, hj, h1, h2, h3, h4, h5⟩ := hs
          have hji := lt_of_inResponse hresp
          exact ⟨j, ti, ic, hresp, by rw [getElem?_snoc_lt hji]; exact hj, h1, h2, h3, h4,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact h5⟩
        | excessiveRetransmission =>
          rw [take_snoc_of_le (Nat.le_refl _), List.take_length]; exact hs
        | userTimeout =>
          rcases hs with ⟨j, te, hresp, hj, hexp⟩ | ⟨j, tc, hresp, hj, hexp⟩
          · have hji := lt_of_inResponse hresp
            exact Or.inl ⟨j, te, hresp, by rw [getElem?_snoc_lt hji]; exact hj,
              by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hexp⟩
          · have hji := lt_of_inResponse hresp
            exact Or.inr ⟨j, tc, hresp, by rw [getElem?_snoc_lt hji]; exact hj,
              by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hexp⟩
      · have : (tr ++ [e]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi

  · exact timestampOfferOk_snoc (fun x m h => (nwr_ne_sent he x m h).elim)
      (fun x m h => (nwr_ne_received he x m h).elim) hTsOffer

#print axioms endpointTraceUntimed_snoc_nonWireReact

end TcpLayerTopDataRfcReactTrace
