import TcpLayerTopCloseUserRfc

/-! # Pure `TcpProtoSpec` snoc lemmas for ABORT `<RST>`, early `CLOSE`, and `RecReads` pair match (Phase 3)

Complements `TcpLayerTopCloseUserRfc` (still 100% pure `TcpProtoSpec` +
`HostForm`, zero Aeneas/Rust dependence):

* `abortRstMore`: canonical `SendMore` metadata for an ABORT `<RST>`.
* `endpoint_snoc_abort_sent`: `EndpointTraceUntimed ∧ NoPendingEndpointObligations`
  across `tr ++ [.sent (abortRstTx ...) (abortRstMore ...)]` immediately after
  `.user t .abort`.
* `endpoint_snoc_close_early_user`: `EndpointTraceUntimed` across
  `tr ++ [.user t .close]` in `Phase.start` / `Phase.synSent` (intermediate
  step for `HostReads`).
* `endpoint_snoc_close_early_closed`: `EndpointTraceUntimed` (and
  `NoPendingEndpointObligations` when `queued = 0`) across
  `(tr ++ [.user t .close]) ++ [.wire (.closed t .userClose)]`.
* `endpoint_snoc_close_early_report`: `EndpointTraceUntimed ∧
  NoPendingEndpointObligations` across
  `(tr ++ [.user t .close, .wire (.closed t .userClose)]) ++ [.report t .closing]`
  when `0 < queued`.
* `recReads_ends_match_pair`: every `.sent`/`.received` in `c.log` for any
  `c ∈ cs nm` matches `c.pair`'s ports and `c.pair.localSocket.address`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim TcpLayerTopCloseUserRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseUserRfc2

/-! ## Small list & `reactionEnd` / `inResponse` helpers -/

private theorem range_filter_snoc {n : Nat} {p : Nat → Bool} (hlast : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]; simp [hlast]

private theorem forall_prefixes_snoc {α : Type} {P : List α × α → Prop} {xs : List α} {e : α}
    (hxs : ∀ pe ∈ prefixes xs, P pe) (he : P (xs, e)) :
    ∀ pe ∈ prefixes (xs ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact hxs pe h
  · exact he

private theorem lt_of_inResponse' {M : Type} {tr : List (Entry M)} {j i : Nat}
    (h : inResponse tr j i = true) : j < i := by
  unfold inResponse at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem takeWhile_append_of_last_false {α : Type} (p : α → Bool) (xs ys : List α)
    (a : α) (ha : p a = false) :
    (xs ++ [a] ++ ys).takeWhile p = (xs ++ [a]).takeWhile p := by
  induction xs with
  | nil => simp [List.takeWhile, ha]
  | cons x rest ih =>
    simp only [List.cons_append, List.takeWhile]
    cases hx : p x
    · rfl
    · simp only [ih]

/-- When `tr` ends in a non-reaction entry (`tr = pre ++ [last]` with `last.isReaction = false`),
appending ANY entry `e` (even `.sent`!) leaves `reactionEnd` unchanged for every `j < tr.length - 1`. -/
theorem reactionEnd_snoc_of_last_nonReaction {M : Type} (pre : List (Entry M))
    (last e : Entry M) (hlast : last.isReaction = false) {j : Nat} (hj : j < pre.length) :
    reactionEnd ((pre ++ [last]) ++ [e]) j = reactionEnd (pre ++ [last]) j := by
  unfold reactionEnd
  dsimp only
  have hle : j + 1 ≤ pre.length := by omega
  have h1 : (pre ++ [last]).drop (j + 1) = pre.drop (j + 1) ++ [last] :=
    List.drop_append_of_le_length hle
  have h2 : ((pre ++ [last]) ++ [e]).drop (j + 1) = (pre.drop (j + 1) ++ [last]) ++ [e] := by
    rw [List.drop_append_of_le_length (by simp; omega), h1]
  rw [h2, h1, takeWhile_append_of_last_false Entry.isReaction (pre.drop (j + 1)) [e] last hlast]

/-! ## `abortRstMore` and `endpoint_snoc_abort_sent` -/

/-- Canonical `SendMore` metadata for an ABORT `<RST>` segment. -/
def abortRstMore {M : Type} (net : Network) (cfg : EndpointConfig) (tr : List (Entry M)) :
    SendMore where
  diffserv := diffservNow cfg tr
  ttl := ttlNow cfg tr
  sourceRoute := (userRoute tr).or (returnRoutes tr).head?
  localAddress := net.localAddress

/-- Appending `.sent (abortRstTx ...) (abortRstMore ...)` immediately after
`.user t .abort` (`tr = pre ++ [.user t .abort]`) preserves `EndpointTraceUntimed`
and `NoPendingEndpointObligations`. -/
theorem endpoint_snoc_abort_sent {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (pre : List (Entry M)) (reopened : Bool) (srcPort dstPort : UInt16) (t : Nat)
    (ts : Option (UInt32 × UInt32) := none)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (pre ++ [.user t .abort]) reopened)
    (hno : NoPendingEndpointObligations cfg a (pre ++ [.user t .abort]) reopened)
    (hne : ended (proj (pre ++ [.user t .abort])) = false)
    (hnrst : awaitingRstClose (proj (pre ++ [.user t .abort])) = false)
    (hnpab : pendingAbort a (proj (pre ++ [.user t .abort])) = false)
    (habMay : abortMayRst a (proj (pre ++ [.user t .abort])) = true)
    (hnla : ¬ (lastAck a (proj (pre ++ [.user t .abort])) = true ∧
               ourFinAcked a (proj (pre ++ [.user t .abort])) = true))
    (hntw : ¬ (timeWait a (proj (pre ++ [.user t .abort])) = true ∧
               twAnchor a (proj (pre ++ [.user t .abort])) + 2 * mslMs ≤ t))
    (hports : ∀ pe ∈ (proj (pre ++ [.user t .abort])).filterMap (fun ev => match ev with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
        | _ => none),
      pe = (srcPort, dstPort))
    (hlocal : (∀ y n, Entry.sent y n ∈ pre ++ [.user t .abort] → n.localAddress = net.localAddress) ∧
              (∀ y n, Entry.received y n ∈ pre ++ [.user t .abort] → n.localAddress = net.localAddress))
    (hts_val : ∀ tv te, ts = some (tv, te) → tv = (cfgOf secret).tsValue net srcPort dstPort t)
    (hts_clk : ts.isSome = true → TsClockOk (cfgOf secret).clock tolPpm (bytesSent (proj (pre ++ [.user t .abort]))) mslMs)
    (hpl_ts : ts.isSome = true → 32 ≤ pathLimit ((cfgOf secret).pathVersion net.version) (proj (pre ++ [.user t .abort]))) :
    let tr := pre ++ [.user t .abort]
    let tx := abortRstTx net srcPort dstPort (sndState a (proj tr)).nxt t ts
    let more := abortRstMore net cfg tr
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.sent tx more]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [.sent tx more]) reopened := by
  intro tr tx more
  set tr' := tr ++ [Entry.sent tx more]
  have htr_len : tr.length = pre.length + 1 := by simp [tr]
  have hlast_at : tr[pre.length]? = some (.user t .abort) := by simp [tr]
  have hre_eq : ∀ j, j < pre.length → reactionEnd tr' j = reactionEnd tr j := fun j hj =>
    reactionEnd_snoc_of_last_nonReaction pre (.user t .abort) (.sent tx more) rfl hj
  have htxf := abortRstTx_fields net srcPort dstPort (sndState a (proj tr)).nxt t ts
  have hrst : tx.seg.header.flags.rst = true := by rw [htxf.2.2.2.2.1]; decide
  have hsyn : tx.seg.header.flags.syn = false := by rw [htxf.2.2.2.2.1]; decide
  have hack : tx.seg.header.flags.ack = false := by rw [htxf.2.2.2.2.1]; decide
  have hfin : tx.seg.header.flags.fin = false := by rw [htxf.2.2.2.2.1]; decide
  have hurg : tx.seg.header.flags.urg = false := by rw [htxf.2.2.2.2.1]; decide
  have hss_false : streamSend a (proj tr) tx.seg = false := by
    unfold streamSend; simp [hrst]
  have hnew_zero : newOctets a (proj tr) tx.seg = 0 := by
    unfold newOctets; simp [hss_false]
  have hka_false : keepAliveForm (sndState a (proj tr)) tx.seg = false := by
    unfold keepAliveForm; simp [hack]
  have hba_false : bareAck a (proj tr) tx.seg = false := by
    unfold bareAck; simp [hack]
  have hret_false : ∀ y, retransmits a (proj tr) tx.seg y = false := by
    intro y; unfold retransmits; simp [hss_false]
  have his_false : tx.seg.isInitialSyn = false := by
    unfold Segment.isInitialSyn; simp [hsyn]
  -- Destructure `EndpointTraceUntimed` and `NoPendingEndpointObligations`
  obtain ⟨hShape, hTimes, hCfgV, hTsNew, hValid,
    hRttClr, hRetTim, hTimRes, hRttSamp, hRttPer,
    hR1, hR2, hTimCl, hKeepA,
    hCongRec, hCaPer, hCwndB, hEceTim, hEcnResp, hCwndRed,
    hClRep, hUrgRep, hSndUrg, hWinUpd, hUserState,
    hOpen, hPush, ⟨hIcmp, hIcmpPmtu⟩, hIpFields, hLossRec, hLocAddr, hRetRoute,
    hSendData, hSendAfter, hFinAfter, hAbortCall, hRecvData,
    hAbortClose, hRefused, hCloseCall, hLossDet, hSynReq, hUserTim, hRepSound,
    hTsOffer, hChallenge, hIsn⟩ := htr
  obtain ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2, hNoLoss1, hNoRepairs,
    hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩ := hno
  -- Timestamps: every element of `tr` has time ≤ `t` (since last element is `.user t .abort`)
  have htime_le : ∀ x ∈ tr, x.time ≤ t := by
    intro x hx
    obtain ⟨idx, hxat⟩ := List.mem_iff_getElem?.mp hx
    have hidx : idx < tr.length := (List.getElem?_eq_some_iff.mp hxat).1
    by_cases hlt : idx < pre.length
    · exact hTimes idx pre.length hlt x (.user t .abort) hxat hlast_at
    · have heq : idx = pre.length := by omega
      subst heq; rw [hlast_at] at hxat; cases hxat; exact Nat.le_refl _
  have hproto_time_le : ∀ ev ∈ proj tr, ev.time ≤ t := by
    intro ev hev
    obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp hev
    have hle := htime_le x hx
    cases x with
    | sent s _ => simp [Entry.event?] at hxe; subst hxe; exact hle
    | received r _ => simp [Entry.event?] at hxe; subst hxe; exact hle
    | wire w => simp [Entry.event?] at hxe; subst hxe; exact hle
    | user t0 uc => cases uc <;> simp [Entry.event?] at hxe; subst hxe; exact hle
    | _ => simp [Entry.event?] at hxe
  have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr') := by
    rw [proj_snoc_sent]
    exact validTraceUntimed_snoc_abort_rst cfgOf secret net tolPpm a (proj tr)
      srcPort dstPort t ts hValid hproto_time_le hne hnrst hnpab habMay hnla hntw hports
      hts_val hts_clk hpl_ts
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by
    rw [proj_snoc_sent]; simp [rxs, List.filterMap_append, Event.rx?]
  have htxs_eq : txs (proj tr') = txs (proj tr) ++ [tx] := by
    rw [proj_snoc_sent]; simp [txs, List.filterMap_append, Event.tx?]
  have hne_recv : ∀ x m, (Entry.sent tx more : Entry M) ≠ .received x m := fun _ _ h => by cases h
  have hne_user : ∀ ti c, (Entry.sent tx more : Entry M) ≠ .user ti c := fun _ _ h => by cases h
  have hne_ref : ∀ ti c er, (Entry.sent tx more : Entry M) ≠ .refused ti c er := fun _ _ _ h => by cases h
  have hne_tim : ∀ ti, (Entry.sent tx more : Entry M) ≠ .timerExpired ti := fun _ h => by cases h
  have hne_rtt : ∀ ti r, (Entry.sent tx more : Entry M) ≠ .rtt ti r := fun _ _ h => by cases h
  have hne_cong : ∀ ti c, (Entry.sent tx more : Entry M) ≠ .congestion ti c := fun _ _ h => by cases h
  have hne_cwnd : ∀ ti, (Entry.sent tx more : Entry M) ≠ .wire (.cwndReduced ti) := fun _ h => by cases h
  have hne_rep : ∀ ti r, (Entry.sent tx more : Entry M) ≠ .report ti r := fun _ _ h => by cases h
  have hne_icmp : ∀ ti ie, (Entry.sent tx more : Entry M) ≠ .icmp ti ie := fun _ _ h => by cases h
  have hne_loss : ∀ ti y, (Entry.sent tx more : Entry M) ≠ .lossDetected ti y := fun _ _ h => by cases h
  have hne_cl : ∀ ti c, (Entry.sent tx more : Entry M) ≠ .wire (.closed ti c) := fun _ _ h => by cases h
  -- Helper: any non-user entry at index `j < tr.length` actually has `j < pre.length`
  have hlt_pre : ∀ j e0, j < tr.length → tr[j]? = some e0 → e0 ≠ .user t .abort → j < pre.length := by
    intro j e0 hj hje hne0
    by_contra hge
    have heq : j = pre.length := by omega
    subst heq; rw [hlast_at] at hje; cases hje; exact hne0 rfl
  refine ⟨⟨?_, ?_, hCfgV, hTsNew, hvalid',
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  -- ShapeOk
  · intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact hShape x h
    · trivial
  -- EntryTimesOk
  · intro i j hij x y hi hj
    by_cases hjlt : j < tr.length
    · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      exact hTimes i j hij x y hi hj
    · have hjeq : j = tr.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
      subst hjeq
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi
      have hy : y = .sent tx more := (Option.some.inj (by simpa [tr'] using hj)).symm
      subst hy
      exact htime_le x (List.mem_of_getElem? hi)
  -- RttClearOk
  · exact forall_prefixes_snoc hRttClr trivial
  -- RetransmitTimingOk
  · refine forall_prefixes_snoc hRetTim ?_
    intro _ y hy; rw [hret_false y] at hy; cases hy
  -- TimeoutResendOk
  · intro i j ti hij hi hout
    dsimp only
    intro x m hj hsack hmid huna hne_data hret z hz
    have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
    by_cases hjlt : j < tr.length
    · rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr _ (by omega)] at hout hsack
      rw [take_snoc_le tr _ (by omega), take_snoc_le tr _ (by omega)] at huna
      rw [take_snoc_le tr _ (by omega)] at hret hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] :=
        fun k hik hkj r m' hk => hmid k hik hkj r m' (by rwa [getElem?_snoc_lt (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimRes i j ti hij hi hout x m hj hsack hmid' huna hne_data hret z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr _ (by omega)], hocc⟩
    · have hjeq : j = tr.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
      subst hjeq
      have hxm : (Entry.sent tx more : Entry M) = .sent x m := Option.some.inj (by simpa [tr'] using hj)
      cases hxm
      exact absurd htxf.2.2.2.2.2.2.2.2 hne_data
  -- RttSamplesOk
  · intro k tk r hk
    have hklt := lt_of_getElem?_snoc_ne hk (hne_rtt tk r).symm
    rw [getElem?_snoc_lt hklt] at hk
    obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hsrc⟩ := hRttSamp k tk r hk
    refine ⟨j, x, m, hjk, by rwa [take_snoc_le tr _ (by omega)],
      by rwa [take_snoc_le tr _ (by omega)], by rwa [take_snoc_le tr _ (by omega)], ?_⟩
    rcases hsrc with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ |
      ⟨hts_on, ts_i, ts_s, ts_n, hts_lt, hts_at, hts_r, hts_ts⟩
    · exact Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr _ (by omega)], by rwa [take_snoc_le tr _ (by omega)], hr,
        by rwa [take_snoc_le tr _ (by omega)]⟩
    · exact Or.inr ⟨by rwa [take_snoc_le tr _ (by omega)], ts_i, ts_s, ts_n, hts_lt,
        by rwa [getElem?_snoc_lt (by omega)], hts_r, hts_ts⟩
  -- RttPerRttOk
  · intro i j s n x m hij _ hi hj hss honce hout hsampling
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr _ (by omega)] at hss honce
    rw [take_snoc_le tr _ (by omega), take_snoc_le tr _ (by omega)] at hout
    have hsamp := (rttSamplingPossible_append a tr [.sent tx more] i j hjlt).mp hsampling
    obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    have hjpre := hlt_pre j (.received x m) hjlt hj (by intro h; cases h)
    exact ⟨k, hik, by rwa [hre_eq j hjpre], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
  -- R1Ok
  · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
    by_cases hjlt : j < tr.length
    · have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr _ (by omega)] at hss1
      rw [take_snoc_le tr _ (by omega)] at hss2 hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
          streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
        fun k hik hkj w o hk hsw =>
          hmid k hik hkj w o (by rwa [getElem?_snoc_lt (by omega)])
            (by rwa [take_snoc_le tr _ (by omega)])
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ :=
        hR1 i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_snoc_lt (by omega)]⟩, fun hron => ?_⟩
      rw [take_snoc_le tr _ (by omega)] at hron
      obtain ⟨k2, t2, h2s, h2r, hk2⟩ := hrep hron
      have hk2lt : k2 < tr.length := by have := h2s.1; omega
      refine ⟨k2, t2, ⟨h2s.1, ?_, ?_⟩, by rwa [take_snoc_le tr _ (by omega)],
        by rwa [getElem?_snoc_lt hk2lt]⟩
      · intro l hkl hlj
        rw [take_snoc_le tr _ (by omega), take_snoc_le tr _ (by omega)]
        exact h2s.2.1 l hkl hlj
      · intro l r m hkl hlj hl ha hp
        rw [getElem?_snoc_lt (by omega)] at hl
        rw [take_snoc_le tr _ (by omega), take_snoc_le tr _ (by omega)]
        exact h2s.2.2 l r m hkl hlj hl ha hp
    · have hjeq : j = tr.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
      subst hjeq
      have hzn : (Entry.sent tx more : Entry M) = .sent z n := Option.some.inj (by simpa [tr'] using hj)
      cases hzn
      rw [take_snoc_le tr _ (le_refl _), List.take_length, hss_false] at hss2; cases hss2
  -- R2Ok
  · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
    · by_cases hjlt : j < tr.length
      · rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr _ (by omega)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        have hzn : (Entry.sent tx more : Entry M) = .sent z n := Option.some.inj (by simpa [tr'] using hj)
        cases hzn
        rw [take_snoc_le tr _ (le_refl _), List.take_length, hss_false] at hss; cases hss
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at heo hr2 hreach hpa
      have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
      rcases hk with hk | ⟨hph, hpo, hk⟩
      · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)],
          Or.inl (by rwa [getElem?_snoc_lt hklt])⟩
      · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)],
          Or.inr ⟨by rwa [take_snoc_le tr _ (by omega)],
            by rwa [take_snoc_le tr _ (by omega)],
            by rwa [getElem?_snoc_lt hklt]⟩⟩
  -- TimeoutCloseOk
  · intro i ti c hc hi
    have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti c).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr _ (by omega)]
    rcases hTimCl i ti c hc hi with
      ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
    · have hjlt : j < i := lt_of_inResponse' hir
      left
      refine ⟨j, te, y, r2, by rwa [inResponse_snoc_le tr _ (by omega)],
        by rwa [getElem?_snoc_lt (by omega)], ?_⟩
      rw [take_snoc_le tr _ (by omega)]
      exact ⟨hpa, heo, hr2, hreach, hsyn⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  -- KeepAliveOk
  · refine forall_prefixes_snoc hKeepA ?_
    intro hka; rw [hka_false] at hka; cases hka
  -- CongestionRecordsOk
  · refine ⟨forall_prefixes_snoc hCongRec.1 trivial,
      fun i ti hi hest hcs heo j x m hij hj hss hdata => ?_,
      fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
      fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
    · by_cases hjlt : j < tr.length
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr _ (by omega)] at hest hcs heo
        rw [take_snoc_le tr _ (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
          hCongRec.2.1 i ti hi hest hcs heo j x m hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hcwnd,
          fun hnr0 => by rw [take_snoc_le tr _ (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        have hxm : (Entry.sent tx more : Entry M) = .sent x m := Option.some.inj (by simpa [tr'] using hj)
        cases hxm
        exact absurd htxf.2.2.2.2.2.2.2.2 hdata
    · by_cases hjlt : j < tr.length
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr _ (by omega)] at hacks hrec hlep hpc
        rw [take_snoc_le tr _ (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
          hCongRec.2.2.1 i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hle⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        have hsn : (Entry.sent tx more : Entry M) = .sent s n := Option.some.inj (by simpa [tr'] using hj)
        cases hsn
        exact absurd htxf.2.2.2.2.2.2.2.2 hdata
    · by_cases hjlt : j < tr.length
      · rw [getElem?_snoc_lt (by omega)] at hi
        rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr _ (by omega)] at hpc hss
        rw [take_snoc_le tr _ (by omega : i + 1 ≤ tr.length)] at hcap
        obtain ⟨k, tk, cv, hik, hkj, hk⟩ :=
          hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have atEnd : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst j
        have sent : (Entry.sent tx more : Entry M) = .sent s n :=
          Option.some.inj (by simpa [tr'] using hj)
        cases sent
        exact absurd htxf.2.2.2.2.2.2.2.2 hdata
  -- CaPerRttOk
  · intro i j s n x m hij hi hj hss hout
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr _ (by omega)] at hss
    rw [take_snoc_le tr _ (by omega), take_snoc_le tr _ (by omega)] at hout
    have hjpre := hlt_pre j (.received x m) hjlt hj (by intro h; cases h)
    have hre_eq' := hre_eq j hjpre
    have hre_le := reactionEnd_le_length tr hjlt
    have hhi_lt : reactionEnd tr j - 1 < tr.length := by
      have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
      omega
    dsimp only
    rw [hre_eq', maxSmssInRange_snoc_lt tr _ hhi_lt]
    simp only [tr', List.length_append, List.length_singleton]
    rw [range_filter_snoc (by simp; omega)]
    refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPer i j s n x m hij hi hj hss hout)
    apply List.map_congr_left
    intro k hk
    have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
    rw [getElem?_snoc_lt hklt, take_snoc_le tr _ (by omega)]
  -- CwndBoundOk
  · refine forall_prefixes_snoc hCwndB ?_
    intro _ hne_data; exact absurd htxf.2.2.2.2.2.2.2.2 hne_data
  -- EceTimerOk
  · refine ⟨fun i x m hi hact hece hecn hred c hcn hcwnd j s n hij hj hnew => ?_,
      fun i x m hi hact hece hecn hred c hcn hcwnd k tk hik hk hmid => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      by_cases hjlt : j < tr.length
      · rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr _ (by omega)] at hecn hred hcn
        rw [take_snoc_le tr _ (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x m hi hact hece hecn hred c hcn hcwnd j s n hij hj hnew
        have hipre := hlt_pre i (.received x m) hilt hi (by intro h; cases h)
        refine ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], ?_⟩
        unfold rtoAtReaction at hle ⊢
        rw [hre_eq i hipre, take_snoc_le tr _ (reactionEnd_le_length tr hilt)]
        exact hle
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        have hsn : (Entry.sent tx more : Entry M) = .sent s n := Option.some.inj (by simpa [tr'] using hj)
        cases hsn
        rw [take_snoc_le tr _ (le_refl _), List.take_length, hnew_zero] at hnew
        omega
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      have hklt := lt_of_getElem?_snoc_ne hk (hne_tim tk).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
      rw [take_snoc_le tr _ (by omega)] at hecn hred hcn
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True) :=
        fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
      have hle := hEceTim.2 i x m hi hact hece hecn hred c hcn hcwnd k tk hik hk hmid'
      have hipre := hlt_pre i (.received x m) hilt hi (by intro h; cases h)
      unfold rtoAtReaction at hle ⊢
      rw [hre_eq i hipre, take_snoc_le tr _ (reactionEnd_le_length tr hilt)]
      exact hle
  -- EcnResponseOk
  · intro i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hne_data
    have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
    rw [getElem?_snoc_lt hilt] at hi
    by_cases hjlt : j < tr.length
    · rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr _ (by omega)] at hest hecn hcn hred
      rw [take_snoc_le tr _ (by omega)] at hss
      obtain ⟨k, tk, c, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hne_data
      exact ⟨k, tk, c, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr _ (by omega)], by rwa [take_snoc_le tr _ (by omega)]⟩
    · have hjeq : j = tr.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
      subst hjeq
      have hsn : (Entry.sent tx more : Entry M) = .sent s n := Option.some.inj (by simpa [tr'] using hj)
      cases hsn
      exact absurd htxf.2.2.2.2.2.2.2.2 hne_data
  -- CwndReducedOk
  · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
      fun i ti hi hest hect j x m hij hj hnsyn hnd hnp => ?_,
      fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
      fun i ti hi => ?_⟩
    · by_cases hjlt : j < tr.length
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr _ (by omega)] at hcv hrec hect
        rw [take_snoc_le tr _ (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        have hxm : (Entry.sent tx more : Entry M) = .sent x m := Option.some.inj (by simpa [tr'] using hj)
        cases hxm
        rw [take_snoc_le tr _ (le_refl _), List.take_length] at hnd
        unfold newData at hnd; simp [hrst] at hnd
    · by_cases hjlt : j < tr.length
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr _ (by omega)] at hest hect
        rw [take_snoc_le tr _ (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        have hxm : (Entry.sent tx more : Entry M) = .sent x m := Option.some.inj (by simpa [tr'] using hj)
        cases hxm
        rw [take_snoc_le tr _ (le_refl _), List.take_length] at hnd
        unfold newData at hnd; simp [hrst] at hnd
    · by_cases hjlt : j < tr.length
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr _ (by omega)] at hest hmay hect hcv hred
        rw [take_snoc_le tr _ (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        have hsn : (Entry.sent tx more : Entry M) = .sent s n := Option.some.inj (by simpa [tr'] using hj)
        cases hsn
        rw [take_snoc_le tr _ (le_refl _), List.take_length] at hnd
        unfold newData at hnd; simp [hrst] at hnd
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_cwnd ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
      refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
      rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, h1, h2, h3, h4⟩
      · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr _ (by omega)], hlt, by rwa [take_snoc_le tr _ (by omega)]⟩
      · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt (by omega)]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rwa [getElem?_snoc_lt (by omega)], h1, h2,
          by rwa [take_snoc_le tr _ (by omega)], by rwa [take_snoc_le tr _ (by omega)]⟩))
  -- CloseReportOk
  · intro i _
    refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hi1 := hNoReset i x m hi hact
      obtain ⟨k, tk, hir, hk⟩ := (hClRep i hi1).1 x m hi hact
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)],
        by rw [getElem?_snoc_lt hklt, take_snoc_le tr _ (by omega)]; exact hk⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hi1 := hNoClosed i ti cl hi hfin
      obtain ⟨k, tk, hir, hk⟩ := (hClRep i hi1).2 ti cl hi hfin
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
  -- UrgentReportOk
  · intro i x m hi _ hact
    dsimp only
    intro hest hfin uOff huo hcu hup
    have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr _ (by omega)] at hest hfin huo hcu hup ⊢
    obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    have hipre := hlt_pre i (.received x m) hilt hi (by intro h; cases h)
    exact ⟨k, tk, n, hik, by rwa [hre_eq i hipre], by rwa [getElem?_snoc_lt hklt], hn⟩
  -- SendUrgentOk
  · refine forall_prefixes_snoc hSndUrg ?_
    intro hnr; rw [hrst] at hnr; cases hnr
  -- WindowUpdateBackedOk
  · intro i x m hi
    dsimp only
    intro hba hwu hall j tj n hji hj hack' hnsyn hnrst hmid
    by_cases hilt : i < tr.length
    · have hjlt : j < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr _ (by omega)] at hba hwu hall ⊢
      rw [take_snoc_le tr _ (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt (by omega)])
      exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack' hnsyn hnrst hmid'
    · have hieq : i = tr.length := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
      subst hieq
      have hxm : (Entry.sent tx more : Entry M) = .sent x m := Option.some.inj (by simpa [tr'] using hi)
      cases hxm
      rw [take_snoc_le tr _ (le_refl _), List.take_length, hba_false] at hba
      cases hba
  -- UserCallsStateOk
  · exact forall_prefixes_snoc hUserState trivial
  -- OpenOk
  · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn' => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti ci).symm
      rw [getElem?_snoc_lt hilt] at hi
      obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
      refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn' hmid => ?_), h3⟩
      · obtain ⟨hla, hs, hr⟩ := h1 l hl
        refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with h | h
          · exact hs x m h
          · cases h; exact hla
        · rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with h | h
          · exact hr x m h
          · exact absurd h.symm (hne_recv x m)
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn' hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_snoc_lt hjlt] at hjn)⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          have hxm : (Entry.sent tx more : Entry M) = .sent x m := Option.some.inj (by simpa [tr'] using hj)
          cases hxm; rw [hsyn] at hsyn'; cases hsyn'
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_ref ti ci er).symm
      rw [getElem?_snoc_lt hilt] at hi
      by_cases hjlt : j < tr.length
      · rw [getElem?_snoc_lt hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn'
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        have hxm : (Entry.sent tx more : Entry M) = .sent x m := Option.some.inj (by simpa [tr'] using hj)
        cases hxm; rw [his_false] at hsyn'; cases hsyn'
  -- PushOk
  · intro hnf
    refine forall_prefixes_snoc (hPush hnf) ?_
    intro hnew; rw [hnew_zero] at hnew; omega
  -- IcmpOk
  · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩, ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_rep ti _).symm
      rw [getElem?_snoc_lt hilt] at hi
      exact hIcmp.1 i ti ci hi
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
      rw [getElem?_snoc_lt hilt] at hi
      refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
      · rw [take_snoc_le tr _ (by omega)] at hinf hron
        have hi1 := hNoIcmp i ti ie hi hsoft hinf hron
        obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
        exact ⟨t', by rwa [getElem?_snoc_lt hi1]⟩
      · refine ⟨fun x m hk hrst' => ?_, fun tk hk => ?_⟩
        · by_cases hklt : k < tr.length
          · have hi1 : i + 1 < tr.length := by omega
            rw [getElem?_snoc_lt hklt] at hk
            rw [take_snoc_le tr _ (by omega)]
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 x m hk hrst'
          · -- `k = tr.length`, and `i < pre.length < tr.length` so `j = pre.length` is `.user t .abort`, not `.report`!
            have hkeq : k = tr.length := by
              have := (List.getElem?_eq_some_iff.mp hk).1; simp [tr'] at this; omega
            have hipre := hlt_pre i (.icmp ti ie) hilt hi (by intro h; cases h)
            obtain ⟨t', r, hj⟩ := hrep pre.length hipre (by omega)
            rw [getElem?_snoc_lt (by omega), hlast_at] at hj
            cases hj
        · have hklt := lt_of_getElem?_snoc_ne hk (hne_cl tk .abort).symm
          have hi1 : i + 1 < tr.length := by omega
          rw [getElem?_snoc_lt hklt] at hk
          have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
            fun j hij hjk => by
              obtain ⟨t', r, hj⟩ := hrep j hij hjk
              exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
          exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
    · exact hIcmpPmtu.append_neutral [Entry.sent tx more]
        (fun idx ti ie => by cases idx <;> simp)
        (fun idx ti lim => by cases idx <;> simp)
  -- IpFieldsOk
  · refine forall_prefixes_snoc hIpFields ?_
    refine ⟨rfl, ?_⟩
    dsimp only [more, abortRstMore]
    cases hur : userRoute tr with
    | some r => rfl
    | none =>
      intro _ hne_rr
      cases hrr : returnRoutes tr with
      | nil => exact absurd hrr hne_rr
      | cons r rs => exact ⟨r, List.mem_cons_self .., rfl⟩
  -- LossRecoveryOk
  · refine ⟨fun i ti y hi _ hep => ?_, ?_,
      fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
      fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
      fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hr => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hipre := hlt_pre i (.lossDetected ti y) hilt hi (by intro h; cases h)
      exact ⟨k, tk, cv, hik, by rwa [hre_eq i hipre], by rwa [getElem?_snoc_lt hklt], hle⟩
    · exact recoveryRoundOk_snoc_noStreamSend hLossRec.2.1 (fun y n h => by
        obtain ⟨rfl, _⟩ := Entry.sent.inj h.symm
        exact hss_false)
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hipre := hlt_pre i (.received x m) hilt hi (by intro h; cases h)
      exact ⟨k, tk, cv, hik, by rwa [hre_eq i hipre], by rwa [getElem?_snoc_lt hklt], hle⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      have hklt := lt_of_getElem?_snoc_ne hk (hne_cong tk cv).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
      rw [take_snoc_le tr _ (by omega)] at hrep
      rw [take_snoc_le tr _ (by omega)] at hcub hpc
      have hipre := hlt_pre i (.received x m) hilt hi (by intro h; cases h)
      rw [hre_eq i hipre] at hrek
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ j →
               ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro j hij hjk e' hj
        have hm := hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
        cases e' with
        | congestion _ c' =>
          intro hre pc' hpc'
          exact hm (by rw [hre_eq i hipre]; exact hre) pc'
            (by rwa [take_snoc_le tr _ (by omega)])
        | _ => exact hm
      exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
    · have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x' m').symm
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      have hi'lt : i' < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hi'lt] at hi'; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr _ (by omega)] at hrep
      rw [take_snoc_le tr _ (by omega)] at hss
      rw [take_snoc_le tr _ (by omega), take_snoc_le tr _ (by omega)] at hout
      have hipre := hlt_pre i (.received x m) hilt hi (by intro h; cases h)
      have hjpre := hlt_pre j (.received x' m') hjlt hj (by intro h; cases h)
      have hre_eq' := hre_eq j hjpre
      have hre_le := reactionEnd_le_length tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      rw [hre_eq'] at hmid ⊢
      rw [maxSmssInRange_snoc_lt tr _ hhi_lt]
      simp only [tr', List.length_append, List.length_singleton]
      rw [range_filter_snoc (by simp; omega)]
      have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ k →
               ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro k hik hkh e' hk
        have hm := hmid k hik hkh e' (by rwa [getElem?_snoc_lt (by omega)])
        cases e' with
        | congestion _ c' =>
          intro hre pc' hpc'
          exact hm (by rw [hre_eq i hipre]; exact hre) pc'
            (by rwa [take_snoc_le tr _ (by omega)])
        | _ => exact hm
      refine le_trans (le_of_eq (congrArg List.sum ?_))
        (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt hklt, take_snoc_le tr _ (by omega)]
    · dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hipre := hlt_pre i (.lossDetected ti y) hilt hi (by intro h; cases h)
      exact ⟨k, tk, cv, pc, hik, by rwa [hre_eq i hipre], by rwa [getElem?_snoc_lt hklt],
        hpc, h1, h2, h3, h4⟩
    · by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr _ (by omega)] at hss hep hr
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc (by
          simp [take_snoc_le tr _ (le_refl _), List.take_length, hss_false])]
        refine le_trans (le_of_eq (congrArg List.length ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hr)
        apply List.filter_congr
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp hk
        rw [getElem?_snoc_lt hklt, take_snoc_le tr _ (by omega)]
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        have hsn : (Entry.sent tx more : Entry M) = .sent s n := Option.some.inj (by simpa [tr'] using hi)
        cases hsn
        rw [take_snoc_le tr _ (le_refl _), List.take_length, hss_false] at hss; cases hss
  -- LocalAddressOk
  · intro i j x m hij hj
    by_cases hjlt : j < tr.length
    · have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt hilt] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_snoc_lt hilt] at hi)⟩
    · have hjeq : j = tr.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
      subst hjeq
      have hilt : i < tr.length := by omega
      have hxm : (Entry.sent tx more : Entry M) = .sent x m := Option.some.inj (by simpa [tr'] using hj)
      cases hxm
      exact ⟨fun y n hi => by
          rw [getElem?_snoc_lt hilt] at hi
          exact (hlocal.1 y n (List.mem_of_getElem? hi)).symm,
        fun y n hi => by
          rw [getElem?_snoc_lt hilt] at hi
          exact (hlocal.2 y n (List.mem_of_getElem? hi)).symm⟩
  -- ReturnRouteFromOptionOk
  · intro x m hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | h
    · exact hRetRoute x m h
    · exact absurd h.symm (hne_recv x m)
  -- SendDataOk
  · refine forall_prefixes_snoc hSendData ?_
    intro hss; rw [hss_false] at hss; cases hss
  -- SendAfterCloseOk
  · exact forall_prefixes_snoc hSendAfter trivial
  -- FinAfterCloseOk
  · refine forall_prefixes_snoc hFinAfter ?_
    intro hf; rw [hfin] at hf; cases hf
  -- AbortCallOk
  · refine forall_prefixes_snoc hAbortCall ?_
    intro _; exact hrst
  -- ReceiveDataOk
  · exact forall_prefixes_snoc hRecvData trivial
  -- AbortCloseOk
  · intro i ti hi
    have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .abort).symm
    rw [getElem?_snoc_lt hilt] at hi
    exfalso
    have hmem : Event.closed ti .abort ∈ proj tr :=
      List.mem_filterMap.mpr ⟨.wire (.closed ti .abort), List.mem_of_getElem? hi, rfl⟩
    have hwp : ∃ p1, (p1, Event.closed ti .abort) ∈ withPrefix (proj tr) := by
      suffices ∀ (acc xs : List Event), Event.closed ti .abort ∈ xs →
          ∃ p1, (p1, Event.closed ti .abort) ∈ withPrefixAux acc xs from this [] (proj tr) hmem
      intro acc xs
      induction xs generalizing acc with
      | nil => intro h; cases h
      | cons z zs ih =>
        intro h; rw [List.mem_cons] at h
        rcases h with rfl | hr
        · exact ⟨acc, List.mem_cons_self ..⟩
        · obtain ⟨p1, hp1⟩ := ih (acc ++ [z]) hr
          exact ⟨p1, List.mem_cons_of_mem _ hp1⟩
    obtain ⟨p1, hp1⟩ := hwp
    have hend : ended (proj tr) = true := by
      unfold ended; exact List.any_eq_true.mpr ⟨(p1, .closed ti .abort), hp1, rfl⟩
    rw [hne] at hend; cases hend
  -- RefusedOk
  · exact forall_prefixes_snoc hRefused trivial
  -- CloseCallOk
  · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .userClose).symm
      rw [getElem?_snoc_lt hilt] at hi
      obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
      exact ⟨j, tj, hij, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr _ (by omega)]⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at hlv hph ⊢
      obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
      refine ⟨fun _ => ?_, fun hq _ => ?_⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
  -- LossDetectedOk
  · exact forall_prefixes_snoc hLossDet trivial
  -- SynRequiresOpenOk
  · exact forall_prefixes_snoc hSynReq trivial
  -- UserTimeoutOk
  · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at hexp
      have hi2 := hNoUtExp i ti hi hexp
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt],
          fun j hij hjk x m => by rw [getElem?_snoc_lt (by omega)]; exact hns j hij hjk x m⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .timeout).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_snoc_le tr _ (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [inResponse_snoc_le tr _ (by omega)]⟩
  -- ReportSoundOk
  · intro i ti r hi
    have hilt := lt_of_getElem?_snoc_ne hi (hne_rep ti r).symm
    rw [getElem?_snoc_lt hilt] at hi
    have hrs := hRepSound i ti r hi
    cases r with
    | closedNormally =>
      obtain ⟨j, tc, cl, hir, hj, hfin'⟩ := hrs
      have hji := lt_of_inResponse' hir
      exact ⟨j, tc, cl, by rwa [inResponse_snoc_le tr _ (by omega)],
        by rwa [getElem?_snoc_lt (by omega)], hfin'⟩
    | aborted =>
      rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
        ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
      · have hji := lt_of_inResponse' hir
        exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le tr _ (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact⟩
      · have hji := lt_of_inResponse' hir
        exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr _ (by omega)],
          by rwa [getElem?_snoc_lt (by omega)]⟩)
      · have hji := lt_of_inResponse' hir
        exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr _ (by omega)],
          by rwa [getElem?_snoc_lt (by omega)]⟩))
      · have hji := lt_of_inResponse' hir
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le tr _ (by omega)],
          by rwa [getElem?_snoc_lt (by omega)]⟩)))
      · have hji := lt_of_inResponse' hir
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le tr _ (by omega)],
          by rwa [getElem?_snoc_lt (by omega)]⟩)))
    | refused =>
      obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
      have hji := lt_of_inResponse' hir
      exact ⟨j, x, m, by rwa [inResponse_snoc_le tr _ (by omega)],
        by rwa [getElem?_snoc_lt (by omega)], hact,
        by rwa [take_snoc_le tr _ (by omega)]⟩
    | closing =>
      obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
      have hji := lt_of_inResponse' hir
      exact ⟨j, tu, by rwa [inResponse_snoc_le tr _ (by omega)],
        by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr _ (by omega)],
        by rwa [take_snoc_le tr _ (by omega)]⟩
    | urgent n =>
      obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin', uOff, huo, hcu, hup, hn⟩ := hrs
      have hjpre := hlt_pre j (.received x m) (by omega) hj (by intro h; cases h)
      exact ⟨j, x, m, hji, by rwa [hre_eq j hjpre],
        by rwa [getElem?_snoc_lt (by omega)], hact,
        by rwa [take_snoc_le tr _ (by omega)], by rwa [take_snoc_le tr _ (by omega)],
        uOff, by rwa [take_snoc_le tr _ (by omega)], by rwa [take_snoc_le tr _ (by omega)],
        by rwa [take_snoc_le tr _ (by omega)], by rwa [take_snoc_le tr _ (by omega)]⟩
    | icmp ipv6 typ code =>
      obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
      have hji := lt_of_inResponse' hir
      exact ⟨j, t0, ie, by rwa [inResponse_snoc_le tr _ (by omega)],
        by rwa [getElem?_snoc_lt (by omega)], h1, h2, h3, h4,
        by rwa [take_snoc_le tr _ (by omega)]⟩
    | excessiveRetransmission =>
      rw [take_snoc_le tr _ (by omega)]; exact hrs
    | userTimeout =>
      rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
      · have hji := lt_of_inResponse' hir
        exact Or.inl ⟨j, te, by rwa [inResponse_snoc_le tr _ (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr _ (by omega)]⟩
      · have hji := lt_of_inResponse' hir
        exact Or.inr ⟨j, tc, by rwa [inResponse_snoc_le tr _ (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr _ (by omega)]⟩
  · refine timestampOfferOk_snoc (fun x m h => ?_) (fun _ _ h => by cases h) hTsOffer
    obtain ⟨rfl, _⟩ := Entry.sent.inj h
    simp [Segment.isSynAck, hsyn]
  · exact hChallenge.snoc_nonReceive hne_recv
  · intro fresh
    apply forall_prefixes_snoc (hIsn fresh)
    intro syn
    rw [hsyn] at syn
    cases syn
  -- NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x m hi hact
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      have := hNoReset i x m hi hact
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti cl hi hfin'
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl).symm
      rw [getElem?_snoc_lt hilt] at hi
      have := hNoClosed i ti cl hi hfin'
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i x m hi hact
      dsimp only
      intro hest hfin' uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at hest hfin' huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin' uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hipre := hlt_pre i (.received x m) hilt hi (by intro h; cases h)
      exact ⟨k, tk, n, hik, by rwa [hre_eq i hipre], by rwa [getElem?_snoc_lt hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at hinf hron
      have := hNoIcmp i ti ie hi hsoft hinf hron
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [tr', tr, List.length_append, List.length_singleton] at h1 ⊢
      exact ⟨by omega, fun hq => by have h2' := h2 hq; simp only [tr, List.length_append, List.length_singleton] at h2'; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hipre := hlt_pre i (.lossDetected ti y) hilt hi (by intro h; cases h)
      exact ⟨k, tk, cv, hik, by rwa [hre_eq i hipre], by rwa [getElem?_snoc_lt hklt], hle⟩
    · intro i x m hi hrep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hipre := hlt_pre i (.received x m) hilt hi (by intro h; cases h)
      exact ⟨k, tk, cv, hik, by rwa [hre_eq i hipre], by rwa [getElem?_snoc_lt hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hipre := hlt_pre i (.lossDetected ti y) hilt hi (by intro h; cases h)
      exact ⟨k, tk, cv, pc, hik, by rwa [hre_eq i hipre], by rwa [getElem?_snoc_lt hklt],
        hpc, h1, h2, h3, h4⟩
    · intro i j s n x m hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr _ (by omega)] at hss honce
      rw [take_snoc_le tr _ (by omega), take_snoc_le tr _ (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [.sent tx more] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hjpre := hlt_pre j (.received x m) hjlt hj (by intro h; cases h)
      exact ⟨k, hik, by rwa [hre_eq j hjpre], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at hexp
      have h0 := hNoUtExp i ti hi hexp
      simp only [tr', tr, List.length_append, List.length_singleton] at h0 ⊢; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .timeout).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr _ (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_snoc_le tr _ (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [inResponse_snoc_le tr _ (by omega)]⟩

/-! ## Unified early-CLOSE snoc steps (`.user t .close`, `.wire (.closed t .userClose)`, `.report t .closing`) -/

/-- Unified `EndpointTraceUntimed` preservation for the 3 single-entry steps of
an early `CLOSE` in `LISTEN` (`Phase.start`) or `SYN-SENT` (`Phase.synSent`):
1. `e = .user t .close` on `tr` (`connectionLive = true`, no prior `closeCall`).
2. `e = .wire (.closed t .userClose)` on `tr = pre ++ [.user t .close]`.
3. `e = .report t .closing` on `tr = pre ++ [.user t .close, .wire (.closed t .userClose)]`
   when `0 < queued a pre`.
Wait: `hno_pre` is `NoPendingEndpointObligations` on the *pre-call* prefix `pre`
(so intermediate steps 1 & 2 work even while the pending early-CLOSE obligation
for `pre.length` is being discharged!). -/
private abbrev NoPendingOther {M : Type} (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) : Prop :=
  (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .reset → i + 1 < tr.length) ∧
  (∀ i ti cl, tr[i]? = some (.wire (.closed ti cl)) → (cl = .finished ∨ cl = .timeWaitDone) →
    i + 1 < tr.length) ∧
  (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
    let p := proj (tr.take i)
    established a (p ++ [.received x]) = true → (peerFinSeq a p).isNone = true →
    let consumed := (receivedStream (tr.take i)).length
    ∀ uOff, rxUrgentOffset a p x = some uOff → consumed < uOff →
    (match rcvUpOffset a p with
     | none => true
     | some v => decide (v ≤ consumed) || decide (v < uOff)) = true →
    ∃ k tk n, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.report tk (.urgent n)) ∧
      n = uOff - consumed) ∧
  (∀ i ti ie, tr[i]? = some (.icmp ti ie) → ie.soft = true →
    ie.seqInFlight a (proj (tr.take i)) = true → reportsOn cfg (tr.take i) = true →
    i + 1 < tr.length) ∧
  (∀ i ti, tr[i]? = some (.timerExpired ti) →
    ∀ y, earliestOutstanding a (proj (tr.take i)) = some y →
    ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 →
    r2ReachedAtTimeout a (tr.take i) y ti r2 = true →
    probesAnswered a (proj (tr.take i)) = false → i + 1 < tr.length) ∧
  (∀ i ti y, tr[i]? = some (.lossDetected ti y) →
    (lossEpisode a (tr.take i)).1 = none →
    ∃ k tk c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion tk c) ∧
      c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss) ∧
  (∀ i x m, tr[i]? = some (.received x m) →
    repairs a (tr.take i) x = true →
    ∃ k tk c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion tk c) ∧
      c.cwnd ≤ c.ssthresh) ∧
  (∀ i ti y, tr[i]? = some (.lossDetected ti y) →
    let p := proj (tr.take i)
    let ep := lossEpisode a (tr.take i)
    ((ep.1.isSome ∧ 1 < sendCount a p y) ∨
      (ep.1.isNone ∧ ∃ w, ep.2 = some w ∧ le32 w.start y = true ∧ lt32 y w.windowEnd = true)) →
    ∃ k tk c pc, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion tk c) ∧
      congestionNow (tr.take i) = some pc ∧
      (c.cwnd < pc.cwnd ∨ pc.cwnd ≤ c.smss) ∧ (c.ssthresh < pc.ssthresh ∨ pc.ssthresh ≤ 2 * c.smss) ∧
      c.cwnd ≤ (if cubicOn (tr.take i) then c.ssthresh else max (pc.cwnd / 2) c.smss) ∧
      c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a p) c.smss) ∧
  PendingRttSamplesOk a tr ∧
  (∀ i ti, tr[i]? = some (.timerExpired ti) → userTimeoutExpiredAt a (tr.take i) ti = true →
    i + 2 < tr.length) ∧
  (∀ i ti, tr[i]? = some (.wire (.closed ti .timeout)) →
    userTimeoutExpiredAt a (tr.take i) ti = true →
    ∃ k tk, tr[k]? = some (.report tk .userTimeout) ∧
      (inResponse tr i k = true ∨
        ∃ j te, j < i ∧ tr[j]? = some (.timerExpired te) ∧
          inResponse tr j i = true ∧ inResponse tr j k = true))

private theorem endpoint_snoc_close_early_core
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (e : Entry M)
    (he_kind : e = .user t .close ∨ e = .wire (.closed t .userClose) ∨ e = .report t .closing)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno_other : NoPendingOther cfg a tr)
    (htime : ∀ x ∈ tr, x.time ≤ t)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [e])))
    (hre_pres : ∀ j < tr.length, (∀ t0, tr[j]? ≠ some (.wire (.closed t0 .userClose))) →
      reactionEnd (tr ++ [e]) j = reactionEnd tr j)
    (huser_ok : e = .user t .close →
      connectionLive a tr reopened = true ∧ tr.any Entry.closeCall = false)
    (hclose_ok : e = .wire (.closed t .userClose) →
      ∃ j, tr.length = j + 1 ∧ tr[j]? = some (.user t .close) ∧
        connectionLive a (tr.take j) reopened = true ∧
        (∀ i ti, i < j → tr[i]? = some (.user ti .close) →
          connectionLive a (tr.take i) reopened = true →
          (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
          i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length)))
    (hclose_call_pre : e = .user t .close →
      ∀ i ti, tr[i]? = some (.user ti .close) →
        connectionLive a (tr.take i) reopened = true →
        (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
        i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length))
    (hrep_ok : e = .report t .closing →
      ∃ j, tr.length = j + 2 ∧ tr[j]? = some (.user t .close) ∧
        tr[j + 1]? = some (.wire (.closed t .userClose)) ∧
        (phase a (proj (tr.take j)) = .start ∨ phase a (proj (tr.take j)) = .synSent) ∧
        0 < queued a (tr.take j) ∧
        (∀ i ti, i < j → tr[i]? = some (.user ti .close) →
          connectionLive a (tr.take i) reopened = true →
          (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
          i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length)))
    (hno_abort : e = .wire (.closed t .userClose) → tr.any Entry.abortCall = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [e]) reopened := by
  set tr' := tr ++ [e]
  have he_time : e.time = t := by rcases he_kind with rfl | rfl | rfl <;> rfl
  have htxs_eq : txs (proj tr') = txs (proj tr) := by
    rcases he_kind with rfl | rfl | rfl
    · rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user, TcpLayerTopCloseUserRfc.txs_snoc_closeRequested]
    · rw [proj_snoc_closed, txs_snoc_closed]
    · rw [proj_snoc_report]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by
    rcases he_kind with rfl | rfl | rfl
    · rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user, TcpLayerTopCloseUserRfc.rxs_snoc_closeRequested]
    · rw [proj_snoc_closed, rxs_snoc_closed]
    · rw [proj_snoc_report]
  have hne_sent : ∀ x m, e ≠ .sent x m := by rcases he_kind with rfl | rfl | rfl <;> intro _ _ h <;> cases h
  have hne_recv : ∀ x m, e ≠ .received x m := by rcases he_kind with rfl | rfl | rfl <;> intro _ _ h <;> cases h
  have hne_ref : ∀ t0 c er, e ≠ .refused t0 c er := by rcases he_kind with rfl | rfl | rfl <;> intro _ _ _ h <;> cases h
  have hne_tim : ∀ t0, e ≠ .timerExpired t0 := by rcases he_kind with rfl | rfl | rfl <;> intro _ h <;> cases h
  have hne_rtt : ∀ t0 r, e ≠ .rtt t0 r := by rcases he_kind with rfl | rfl | rfl <;> intro _ _ h <;> cases h
  have hne_cong : ∀ t0 c, e ≠ .congestion t0 c := by rcases he_kind with rfl | rfl | rfl <;> intro _ _ h <;> cases h
  have hne_cwnd : ∀ t0, e ≠ .wire (.cwndReduced t0) := by rcases he_kind with rfl | rfl | rfl <;> intro _ h <;> cases h
  have hne_icmp : ∀ t0 ie, e ≠ .icmp t0 ie := by rcases he_kind with rfl | rfl | rfl <;> intro _ _ h <;> cases h
  have hne_loss : ∀ t0 y, e ≠ .lossDetected t0 y := by rcases he_kind with rfl | rfl | rfl <;> intro _ _ h <;> cases h
  have hne_cl_ab : ∀ t0, e ≠ .wire (.closed t0 .abort) := by rcases he_kind with rfl | rfl | rfl <;> intro _ h <;> cases h
  have hne_cl_to : ∀ t0 c, (c = .timeout ∨ c = .toListenTimeout) → e ≠ .wire (.closed t0 c) := by
    intro t0 c hc; rcases he_kind with rfl | rfl | rfl <;> rcases hc with rfl | rfl <;> intro h <;> cases h
  have hne_cl_fin : ∀ t0 c, (c = .finished ∨ c = .timeWaitDone) → e ≠ .wire (.closed t0 c) := by
    intro t0 c hc; rcases he_kind with rfl | rfl | rfl <;> rcases hc with rfl | rfl <;> intro h <;> cases h
  obtain ⟨hShape, hTimes, hCfgV, hTsNew, _,
    hRttClr, hRetTim, hTimRes, hRttSamp, hRttPer,
    hR1, hR2, hTimCl, hKeepA,
    hCongRec, hCaPer, hCwndB, hEceTim, hEcnResp, hCwndRed,
    hClRep, hUrgRep, hSndUrg, hWinUpd, hUserState,
    hOpen, hPush, ⟨hIcmp, hIcmpPmtu⟩, hIpFields, hLossRec, hLocAddr, hRetRoute,
    hSendData, hSendAfter, hFinAfter, hAbortCall, hRecvData,
    hAbortClose, hRefused, hCloseCall, hLossDet, hSynReq, hUserTim, hRepSound,
    hTsOffer, hChallenge, hIsn⟩ := htr
  obtain ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoR2, hNoLoss1, hNoRepairs,
    hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩ := hno_other
  refine ⟨?_, ?_, hCfgV, hTsNew, hvalid',
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- ShapeOk
  · intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact hShape x h
    · rcases he_kind with rfl | rfl | rfl <;> trivial
  -- EntryTimesOk
  · intro i j hij x y hi hj
    by_cases hjlt : j < tr.length
    · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      exact hTimes i j hij x y hi hj
    · have hjeq : j = tr.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
      subst hjeq
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi
      have hy : y = e := (Option.some.inj (by simpa [tr'] using hj)).symm
      subst hy; rw [he_time]
      exact htime x (List.mem_of_getElem? hi)
  -- RttClearOk, RetransmitTimingOk
  · exact forall_prefixes_snoc hRttClr (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  · exact forall_prefixes_snoc hRetTim (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- TimeoutResendOk
  · intro i j ti hij hi hout
    dsimp only
    intro x m hj hsack hmid huna hne_data hret z hz
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hout hsack
    rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at huna
    rw [take_snoc_le tr e (by omega)] at hret hz
    have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = [] :=
      fun k hik hkj r m' hk => hmid k hik hkj r m' (by rwa [getElem?_snoc_lt (by omega)])
    obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
      hTimRes i j ti hij hi hout x m hj hsack hmid' huna hne_data hret z hz
    exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
      by rwa [take_snoc_le tr e (by omega)], hocc⟩
  -- RttSamplesOk
  · intro k tk r hk
    have hklt := lt_of_getElem?_snoc_ne hk (hne_rtt tk r).symm
    rw [getElem?_snoc_lt hklt] at hk
    obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hsrc⟩ := hRttSamp k tk r hk
    refine ⟨j, x, m, hjk, by rwa [take_snoc_le tr e (by omega)],
      by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], ?_⟩
    rcases hsrc with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ |
      ⟨hts_on, ts_i, ts_s, ts_n, hts_lt, hts_at, hts_r, hts_ts⟩
    · exact Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], hr,
        by rwa [take_snoc_le tr e (by omega)]⟩
    · exact Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], ts_i, ts_s, ts_n, hts_lt,
        by rwa [getElem?_snoc_lt (by omega)], hts_r, hts_ts⟩
  -- RttPerRttOk
  · intro i j s n x m hij _ hi hj hss honce hout hsampling
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hss honce
    rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
    have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
    obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, hik, by rwa [hre_pres j hjlt (fun _ h => by rw [hj] at h; cases h)], tk, r,
      by rwa [getElem?_snoc_lt hklt]⟩
  -- R1Ok
  · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent z n).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hss1
    rw [take_snoc_le tr e (by omega)] at hss2 hreach hpa
    have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
        streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
      fun k hik hkj w o hk hsw =>
        hmid k hik hkj w o (by rwa [getElem?_snoc_lt (by omega)])
          (by rwa [take_snoc_le tr e (by omega)])
    obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ :=
      hR1 i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
    refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_snoc_lt (by omega)]⟩, fun hron => ?_⟩
    rw [take_snoc_le tr e (by omega)] at hron
    obtain ⟨k2, t2, h2s, h2r, hk2⟩ := hrep hron
    have hk2lt : k2 < tr.length := by have := h2s.1; omega
    refine ⟨k2, t2, ⟨h2s.1, ?_, ?_⟩, by rwa [take_snoc_le tr e (by omega)],
      by rwa [getElem?_snoc_lt hk2lt]⟩
    · intro l hkl hlj
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]
      exact h2s.2.1 l hkl hlj
    · intro l r m hkl hlj hl ha hp
      rw [getElem?_snoc_lt (by omega)] at hl
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]
      exact h2s.2.2 l r m hkl hlj hl ha hp
  -- R2Ok
  · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent z n).symm
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss hout hr2 ⊢
      exact hR2.1 j z n hj hss y hocc hout r2 hr2
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
      have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
      rcases hk with hk | ⟨hph, hpo, hk⟩
      · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
          Or.inl (by rwa [getElem?_snoc_lt hklt])⟩
      · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
          Or.inr ⟨by rwa [take_snoc_le tr e (by omega)],
            by rwa [take_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt hklt]⟩⟩
  -- TimeoutCloseOk
  · intro i ti c hc hi
    have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_to ti c hc).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)]
    rcases hTimCl i ti c hc hi with
      ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
    · have hjlt : j < i := lt_of_inResponse' hir
      left
      refine ⟨j, te, y, r2, by rwa [inResponse_snoc_le tr e (by omega)],
        by rwa [getElem?_snoc_lt (by omega)], ?_⟩
      rw [take_snoc_le tr e (by omega)]
      exact ⟨hpa, heo, hr2, hreach, hsyn⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  -- KeepAliveOk
  · exact forall_prefixes_snoc hKeepA (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- CongestionRecordsOk
  · refine ⟨forall_prefixes_snoc hCongRec.1 (by rcases he_kind with rfl | rfl | rfl <;> trivial),
      fun i ti hi hest hcs heo j x m hij hj hss hdata => ?_,
      fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
      fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hest hcs heo
      rw [take_snoc_le tr e (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
        hCongRec.2.1 i ti hi hest hcs heo j x m hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hcwnd,
        fun hnr0 => by rw [take_snoc_le tr e (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hacks hrec hlep hpc
      rw [take_snoc_le tr e (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
        hCongRec.2.2.1 i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hle⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
      rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hpc hss
      rw [take_snoc_le tr e (by omega : i + 1 ≤ tr.length)] at hcap
      obtain ⟨a, tk, cv, hik, hkj, ha⟩ :=
        hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
      exact ⟨a, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
  -- CaPerRttOk
  · intro i j s n x m hij hi hj hss hout
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hss
    rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
    have hre_eq := hre_pres j hjlt (fun _ h => by rw [hj] at h; cases h)
    have hre_le := reactionEnd_le_length tr hjlt
    have hhi_lt : reactionEnd tr j - 1 < tr.length := by
      have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
      omega
    dsimp only
    rw [hre_eq, maxSmssInRange_snoc_lt tr e hhi_lt]
    simp only [tr', List.length_append, List.length_singleton]
    rw [range_filter_snoc (by simp; omega)]
    refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPer i j s n x m hij hi hj hss hout)
    apply List.map_congr_left
    intro k hk
    have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
    rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
  -- CwndBoundOk
  · exact forall_prefixes_snoc hCwndB (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- EceTimerOk
  · refine ⟨fun i x m hi hact hece hecn hred c hcn hcwnd j s n hij hj hnew => ?_,
      fun i x m hi hact hece hecn hred c hcn hcwnd k tk hik hk hmid => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hecn hred hcn
      rw [take_snoc_le tr e (by omega)] at hnew
      obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
        hEceTim.1 i x m hi hact hece hecn hred c hcn hcwnd j s n hij hj hnew
      refine ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], ?_⟩
      unfold rtoAtReaction at hle ⊢
      rw [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h),
        take_snoc_le tr e (reactionEnd_le_length tr hilt)]
      exact hle
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      have hklt := lt_of_getElem?_snoc_ne hk (hne_tim tk).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
      rw [take_snoc_le tr e (by omega)] at hecn hred hcn
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True) :=
        fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
      have hle := hEceTim.2 i x m hi hact hece hecn hred c hcn hcwnd k tk hik hk hmid'
      unfold rtoAtReaction at hle ⊢
      rw [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h),
        take_snoc_le tr e (reactionEnd_le_length tr hilt)]
      exact hle
  -- EcnResponseOk
  · intro i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hne_data
    have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hest hecn hcn hred
    rw [take_snoc_le tr e (by omega)] at hss
    obtain ⟨k, tk, c, hik, hkj, hk, h1, h2⟩ :=
      hEcnResp i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hne_data
    exact ⟨k, tk, c, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
      by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
  -- CwndReducedOk
  · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
      fun i ti hi hest hect j x m hij hj hnsyn hnd hnp => ?_,
      fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
      fun i ti hi => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hcv hrec hect
      rw [take_snoc_le tr e (by omega)] at hnd hnp
      obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hest hect
      rw [take_snoc_le tr e (by omega)] at hnd hnp
      obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect j x m hij hj hnsyn hnd hnp
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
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
  -- CloseReportOk
  · intro i _
    refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hi1 := hNoReset i x m hi hact
      obtain ⟨k, tk, hir, hk⟩ := (hClRep i hi1).1 x m hi hact
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
        by rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]; exact hk⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_fin ti cl hfin).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hi1 := hNoClosed i ti cl hi hfin
      obtain ⟨k, tk, hir, hk⟩ := (hClRep i hi1).2 ti cl hi hfin
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
  -- UrgentReportOk
  · intro i x m hi _ hact
    dsimp only
    intro hest hfin uOff huo hcu hup
    have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
    obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, n, hik, by rwa [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)],
      by rwa [getElem?_snoc_lt hklt], hn⟩
  -- SendUrgentOk
  · exact forall_prefixes_snoc hSndUrg (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- WindowUpdateBackedOk
  · intro i x m hi
    dsimp only
    intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
    have hilt := lt_of_getElem?_snoc_ne hi (hne_sent x m).symm
    have hjlt : j < tr.length := by omega
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hba hwu hall ⊢
    rw [take_snoc_le tr e (by omega)]
    have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
      fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt (by omega)])
    exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
  -- UserCallsStateOk
  · refine forall_prefixes_snoc hUserState ?_
    rcases he_kind with rfl | rfl | rfl
    · obtain ⟨hlv, hnc⟩ := huser_ok rfl
      exact ⟨hlv, fun ⟨hc, _⟩ => by rw [hnc] at hc; cases hc⟩
    · trivial
    · trivial
  -- OpenOk
  · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
    · by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h
            · exact hs x m h
            · exact absurd h.symm (hne_sent x m)
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h
            · exact hr x m h
            · exact absurd h.symm (hne_recv x m)
        · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
          rw [getElem?_snoc_lt hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_snoc_lt hjlt] at hjn)⟩
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        have heq : e = .user ti ci := Option.some.inj (by simpa [tr'] using hi)
        rcases he_kind with rfl | rfl | rfl <;> cases heq
        exact ⟨(fun _ h => by rcases h with ⟨_, _, h⟩ | h <;> cases h),
          (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
      exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
  -- PushOk
  · intro hnf; exact forall_prefixes_snoc (hPush hnf) (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- IcmpOk
  · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩, ?_⟩
    · by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi; exact hIcmp.1 i ti ci hi
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        rcases he_kind with rfl | rfl | rfl <;> simp [tr'] at hi
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
      rw [getElem?_snoc_lt hilt] at hi
      refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
      · rw [take_snoc_le tr e (by omega)] at hinf hron
        have hi1 := hNoIcmp i ti ie hi hsoft hinf hron
        obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
        exact ⟨t', by rwa [getElem?_snoc_lt hi1]⟩
      · refine ⟨fun x m hk hrst => ?_, fun tk hk => ?_⟩
        · have hklt := lt_of_getElem?_snoc_ne hk (hne_sent x m).symm
          have hi1 : i + 1 < tr.length := by omega
          rw [getElem?_snoc_lt hklt] at hk
          rw [take_snoc_le tr e (by omega)]
          have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
            fun j hij hjk => by
              obtain ⟨t', r, hj⟩ := hrep j hij hjk
              exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
          exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 x m hk hrst
        · have hklt := lt_of_getElem?_snoc_ne hk (hne_cl_ab tk).symm
          have hi1 : i + 1 < tr.length := by omega
          rw [getElem?_snoc_lt hklt] at hk
          have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
            fun j hij hjk => by
              obtain ⟨t', r, hj⟩ := hrep j hij hjk
              exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
          exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
    · exact hIcmpPmtu.append_neutral [e]
        (fun idx ti ie => by rcases he_kind with rfl | rfl | rfl <;> cases idx <;> simp)
        (fun idx ti lim => by rcases he_kind with rfl | rfl | rfl <;> cases idx <;> simp)
  -- IpFieldsOk
  · exact forall_prefixes_snoc hIpFields (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- LossRecoveryOk
  · refine ⟨fun i ti y hi _ hep => ?_, ?_,
      fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
      fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
      fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hr => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · exact recoveryRoundOk_snoc_nonSend hLossRec.2.1 hne_sent
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      have hklt := lt_of_getElem?_snoc_ne hk (hne_cong tk cv).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
      rw [take_snoc_le tr e (by omega)] at hrep
      rw [take_snoc_le tr e (by omega)] at hcub hpc
      rw [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)] at hrek
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ j →
               ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro j hij hjk e' hj
        have hm := hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
        cases e' with
        | congestion _ c' =>
          intro hre pc' hpc'
          exact hm (by rw [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)]; exact hre) pc'
            (by rwa [take_snoc_le tr e (by omega)])
        | _ => exact hm
      exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
    · have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x' m').symm
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      have hi'lt : i' < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hi'lt] at hi'; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hrep
      rw [take_snoc_le tr e (by omega)] at hss
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hre_eq := hre_pres j hjlt (fun _ h => by rw [hj] at h; cases h)
      have hre_le := reactionEnd_le_length tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      rw [hre_eq] at hmid ⊢
      rw [maxSmssInRange_snoc_lt tr e hhi_lt]
      simp only [tr', List.length_append, List.length_singleton]
      rw [range_filter_snoc (by simp; omega)]
      have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ k →
               ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro k hik hkh e' hk
        have hm := hmid k hik hkh e' (by rwa [getElem?_snoc_lt (by omega)])
        cases e' with
        | congestion _ c' =>
          intro hre pc' hpc'
          exact hm (by rw [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)]; exact hre) pc'
            (by rwa [take_snoc_le tr e (by omega)])
        | _ => exact hm
      refine le_trans (le_of_eq (congrArg List.sum ?_))
        (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
    · dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)],
        by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_sent s n).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hss hep hr
      simp only [tr', List.length_append, List.length_singleton]
      rw [range_filter_snoc (by rcases he_kind with rfl | rfl | rfl <;> simp)]
      refine le_trans (le_of_eq (congrArg List.length ?_))
        (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hr)
      apply List.filter_congr
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp hk
      rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
  -- LocalAddressOk
  · intro i j x m hij hj
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt hjlt] at hj
    obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
    exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt hilt] at hi),
      fun y n hi => h2 y n (by rwa [getElem?_snoc_lt hilt] at hi)⟩
  -- ReturnRouteFromOptionOk
  · intro x m hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | h
    · exact hRetRoute x m h
    · exact absurd h.symm (hne_recv x m)
  -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
  · exact forall_prefixes_snoc hSendData (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  · exact forall_prefixes_snoc hSendAfter (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  · exact forall_prefixes_snoc hFinAfter (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  · refine forall_prefixes_snoc hAbortCall ?_
    rcases he_kind with rfl | rfl | rfl
    · intro _; trivial
    · intro hab; rw [hno_abort rfl] at hab; cases hab
    · intro _; trivial
  · exact forall_prefixes_snoc hRecvData (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- AbortCloseOk
  · intro i ti hi
    have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_ab ti).symm
    rw [getElem?_snoc_lt hilt] at hi
    rcases hAbortClose i ti hi with
      ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
      ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
    · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [getElem?_snoc_lt (by omega)], hrec,
        by rw [htxs_eq]; exact ht1, by rw [hrxs_eq]; exact hr1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [getElem?_snoc_lt (by omega)], hhard,
        by rwa [take_snoc_le tr e (by omega)]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩))))
    · have hjl := TcpProtoSpec.lt_of_inResponse hji
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
        by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)]⟩))))
  -- RefusedOk
  · exact forall_prefixes_snoc hRefused (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- CloseCallOk
  · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
    · by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        rcases he_kind with rfl | rfl | rfl
        · simp [tr'] at hi
        · obtain ⟨j, hlen, hj, hlv, -⟩ := hclose_ok rfl
          exact ⟨j, t, hlen, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr _ (by omega)]⟩
        · simp [tr'] at hi
    · by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
        rcases he_kind with rfl | rfl | rfl
        · obtain ⟨hi1, hi2⟩ := hclose_call_pre rfl i ti hi hlv hph
          refine ⟨fun _ => ?_, fun hq _ => ?_⟩
          · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
            have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
          · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
            have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
        · obtain ⟨j, hlen, hj, -, hpre⟩ := hclose_ok rfl
          by_cases hij : i < j
          · obtain ⟨hi1, hi2⟩ := hpre i ti hij hi hlv hph
            refine ⟨fun _ => ?_, fun hq _ => ?_⟩
            · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
              have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
              exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
            · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
              have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
              exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
          · have heqj : i = j := by omega
            subst heqj
            refine ⟨fun _ => ⟨tr.length, t, ?_, by simp [tr']⟩, fun _ h2 => by simp [tr'] at h2; omega⟩
            rw [hlen]; exact inResponse_next tr' i
        · obtain ⟨j, hlen, hj, hj1, -, -, hpre⟩ := hrep_ok rfl
          by_cases hij : i < j
          · obtain ⟨hi1, hi2⟩ := hpre i ti hij hi hlv hph
            refine ⟨fun _ => ?_, fun hq _ => ?_⟩
            · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
              have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
              exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
            · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
              have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
              exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
          · by_cases heqj : i = j
            · subst heqj
              refine ⟨fun _ => ⟨i + 1, t, inResponse_next tr' i, by rw [getElem?_snoc_lt (by omega)]; exact hj1⟩,
                fun _ _ => ⟨i + 2, t, ?_, by simp [tr', hlen]⟩⟩
              unfold inResponse
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
              refine ⟨by omega, fun k hk => ?_⟩
              by_cases hki : k ≤ i
              · exact Or.inl hki
              · have hk1 : k = i + 1 := by omega
                subst hk1
                right
                rw [getElem?_snoc_lt (by omega), hj1]
                rfl
            · have hi1 : i = j + 1 := by omega
              subst hi1; rw [hj1] at hi; cases hi
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        exact ⟨fun h1 => by simp [tr'] at h1, fun _ h2 => by simp [tr'] at h2⟩
  -- LossDetectedOk, SynRequiresOpenOk
  · exact forall_prefixes_snoc hLossDet (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  · exact forall_prefixes_snoc hSynReq (by rcases he_kind with rfl | rfl | rfl <;> trivial)
  -- UserTimeoutOk
  · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      have hi2 := hNoUtExp i ti hi hexp
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt],
          fun j hij hjk x m => by rw [getElem?_snoc_lt (by omega)]; exact hns j hij hjk x m⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_to ti .timeout (Or.inl rfl)).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩
  -- ReportSoundOk
  · intro i ti r hi
    by_cases hilt : i < tr.length
    · rw [getElem?_snoc_lt hilt] at hi
      have hrs := hRepSound i ti r hi
      cases r with
      | closedNormally =>
        obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
        have hji := lt_of_inResponse' hir
        exact ⟨j, tc, cl, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hfin⟩
      | aborted =>
        rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
          ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
        · have hji := lt_of_inResponse' hir
          exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], hact⟩
        · have hji := lt_of_inResponse' hir
          exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)
        · have hji := lt_of_inResponse' hir
          exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩))
        · have hji := lt_of_inResponse' hir
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)))
        · have hji := lt_of_inResponse' hir
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)))
      | refused =>
        obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
        have hji := lt_of_inResponse' hir
        exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | closing =>
        obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
        have hji := lt_of_inResponse' hir
        exact ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
      | urgent n =>
        obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
        exact ⟨j, x, m, hji, by rwa [hre_pres j (by omega) (fun _ h => by rw [hj] at h; cases h)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          uOff, by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      | icmp ipv6 typ code =>
        obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
        have hji := lt_of_inResponse' hir
        exact ⟨j, t0, ie, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], h1, h2, h3, h4,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | excessiveRetransmission =>
        rw [take_snoc_le tr e (by omega)]; exact hrs
      | userTimeout =>
        rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
        · have hji := lt_of_inResponse' hir
          exact Or.inl ⟨j, te, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
        · have hji := lt_of_inResponse' hir
          exact Or.inr ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
    · have hieq : i = tr.length := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
      subst hieq
      rcases he_kind with rfl | rfl | rfl
      · simp [tr'] at hi
      · simp [tr'] at hi
      · have hreq : (Entry.report t .closing : Entry M) = .report ti r :=
          Option.some.inj (by simpa [tr'] using hi)
        cases hreq
        obtain ⟨j, hlen, hj, hj1, hph, hq, -⟩ := hrep_ok rfl
        refine ⟨j, t, ?_, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr _ (by omega)], by rwa [take_snoc_le tr _ (by omega)]⟩
        unfold inResponse
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
        refine ⟨by omega, fun k hk => ?_⟩
        by_cases hkj : k ≤ j
        · exact Or.inl hkj
        · have hk1 : k = j + 1 := by omega
          subst hk1
          right
          rw [getElem?_snoc_lt (by omega), hj1]
          rfl
  · exact timestampOfferOk_snoc (fun _ _ h => absurd h (hne_sent _ _))
      (fun _ _ h => absurd h (hne_recv _ _)) hTsOffer
  · exact hChallenge.snoc_nonReceive hne_recv
  · exact hIsn.snoc_nonSend hne_sent

private theorem noPending_other_snoc {M : Type}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)} {e : Entry M}
    (hre_pres : ∀ j < tr.length, (∀ t0, tr[j]? ≠ some (.wire (.closed t0 .userClose))) →
      reactionEnd (tr ++ [e]) j = reactionEnd tr j)
    (hne_recv : ∀ x m, e ≠ .received x m)
    (hne_tim : ∀ ti, e ≠ .timerExpired ti)
    (hne_icmp : ∀ ti ie, e ≠ .icmp ti ie)
    (hne_loss : ∀ ti y, e ≠ .lossDetected ti y)
    (hne_cl_to : ∀ ti, e ≠ .wire (.closed ti .timeout))
    (hne_cl_fin : ∀ ti c, (c = .finished ∨ c = .timeWaitDone) → e ≠ .wire (.closed ti c))
    (hno : NoPendingOther cfg a tr) :
    NoPendingOther cfg a (tr ++ [e]) := by
  set tr' := tr ++ [e]
  obtain ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoR2, hNoLoss1, hNoRepairs,
    hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩ := hno
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x m hi hact
    have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
    rw [getElem?_snoc_lt hilt] at hi
    have := hNoReset i x m hi hact
    simp only [tr', List.length_append, List.length_singleton]; omega
  · intro i ti cl hi hfin
    have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_fin ti cl hfin).symm
    rw [getElem?_snoc_lt hilt] at hi
    have := hNoClosed i ti cl hi hfin
    simp only [tr', List.length_append, List.length_singleton]; omega
  · intro i x m hi hact; dsimp only; intro hest hfin uOff huo hcu hup
    have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
    obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, n, hik, by rwa [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)],
      by rwa [getElem?_snoc_lt hklt], hn⟩
  · intro i ti ie hi hsoft hinf hron
    have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)] at hinf hron
    have := hNoIcmp i ti ie hi hsoft hinf hron
    simp only [tr', List.length_append, List.length_singleton]; omega
  · intro i ti hi y heo r2 hr2 hreach hpa
    have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
    have := hNoR2 i ti hi y heo r2 hr2 hreach hpa
    simp only [tr', List.length_append, List.length_singleton]; omega
  · intro i ti y hi hep
    have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)] at hep ⊢
    obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, cv, hik, by rwa [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)],
      by rwa [getElem?_snoc_lt hklt], hle⟩
  · intro i x m hi hrep
    have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)] at hrep
    obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, cv, hik, by rwa [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)],
      by rwa [getElem?_snoc_lt hklt], hle⟩
  · intro i ti y hi; dsimp only; intro hdisj
    have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)] at hdisj ⊢
    obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, cv, pc, hik, by rwa [hre_pres i hilt (fun _ h => by rw [hi] at h; cases h)],
      by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
  · intro i j s n x m hij hi hj hss honce hout hsampling
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hss honce
    rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
    have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
    obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, hik, by rwa [hre_pres j hjlt (fun _ h => by rw [hj] at h; cases h)], tk, r,
      by rwa [getElem?_snoc_lt hklt]⟩
  · intro i ti hi hexp
    have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)] at hexp
    have := hNoUtExp i ti hi hexp
    simp only [tr', List.length_append, List.length_singleton]; omega
  · intro i ti hi hexp
    have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_to ti).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)] at hexp
    obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
    rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
    · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
    · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩

/-- Clean 2-step & 3-step early-CLOSE bundle:
Given `EndpointTraceUntimed` and `NoPendingEndpointObligations` on `tr` in
`Phase.start ∨ Phase.synSent` (with `ended = false`, `awaitingRstClose = false`,
`pendingAbort = false`, `connectionLive = true`, no prior `closeCall`, no prior
`abortCall`), proves:
1. `EndpointTraceUntimed` on `tr ++ [.user t .close]`,
2. `EndpointTraceUntimed` on `tr ++ [.user t .close, .wire (.closed t .userClose)]`,
   AND `NoPendingEndpointObligations` if `queued a tr = 0`,
3. `EndpointTraceUntimed ∧ NoPendingEndpointObligations` on
   `tr ++ [.user t .close, .wire (.closed t .userClose), .report t .closing]`
   if `0 < queued a tr`. -/
theorem endpoint_close_early_steps {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (htime : ∀ x ∈ tr, x.time ≤ t)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hnpab : pendingAbort a (proj tr) = false)
    (hph : phase a (proj tr) = .start ∨ phase a (proj tr) = .synSent)
    (hnla : lastAck a (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hlive : connectionLive a tr reopened = true)
    (hnoclose : tr.any Entry.closeCall = false)
    (hnoabort : tr.any Entry.abortCall = false) :
    let tr1 := tr ++ [Entry.user t .close]
    let tr2 := tr1 ++ [Entry.wire (.closed t .userClose)]
    let tr3 := tr2 ++ [Entry.report t .closing]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened ∧
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened ∧
    (queued a tr = 0 → NoPendingEndpointObligations cfg a tr2 reopened) ∧
    (0 < queued a tr →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr3 reopened ∧
      NoPendingEndpointObligations cfg a tr3 reopened) := by
  intro tr1 tr2 tr3
  have hno_other0 : NoPendingOther cfg a tr :=
    ⟨hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.2.1, hno.2.2.2.2.2.2.1,
      hno.2.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2.2.2.1,
      hno.2.2.2.2.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2.2.2.2.2⟩
  have hvalid0 := htr.2.2.2.2.1
  have hproto_le : ∀ ev ∈ proj tr, ev.time ≤ t := by
    intro ev hev
    obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp hev
    have hle := htime x hx
    cases x with
    | sent s _ => simp [Entry.event?] at hxe; subst hxe; exact hle
    | received r _ => simp [Entry.event?] at hxe; subst hxe; exact hle
    | wire w => simp [Entry.event?] at hxe; subst hxe; exact hle
    | user t0 uc => cases uc <;> simp [Entry.event?] at hxe; subst hxe; exact hle
    | _ => simp [Entry.event?] at hxe
  have hre1 : ∀ j < tr.length, (∀ t0, tr[j]? ≠ some (.wire (.closed t0 .userClose))) →
      reactionEnd tr1 j = reactionEnd tr j := fun j hj _ =>
    reactionEnd_snoc_nonReaction tr (.user t .close) rfl hj
  -- Step 1: tr1 = tr ++ [.user t .close]
  have hvalid1 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr1) := by
    rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user]
    exact TcpLayerTopCloseUserRfc.validTraceUntimed_snoc_closeRequested cfgOf secret net tolPpm a
      (proj tr) t hvalid0 hproto_le hne hnrst hnpab
      (fun ⟨h, _⟩ => by rw [hnla] at h; cases h) (fun ⟨h, _⟩ => by rw [hntw] at h; cases h)
  have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened :=
    endpoint_snoc_close_early_core cfgOf secret net tolPpm cfg a tr reopened t (.user t .close)
      (Or.inl rfl) htr hno_other0 htime hvalid1
      hre1
      (fun _ => ⟨hlive, hnoclose⟩) (fun h => by cases h) (fun _ => hno.2.2.2.2.1)
      (fun h => by cases h) (fun h => by cases h)
  have hno_other1 := noPending_other_snoc (cfg := cfg) (a := a) (tr := tr)
    (e := .user t .close) hre1 (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ h => by cases h) hno_other0
  have htime1 : ∀ x ∈ tr1, x.time ≤ t := by
    intro x hx; rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact htime x h
    · exact Nat.le_refl _
  have hvalid2 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr2) := by
    rw [proj_snoc_closed]
    have hproto_le1 : ∀ ev ∈ proj tr1, ev.time ≤ t := by
      intro ev hev
      rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user, List.mem_append, List.mem_singleton] at hev
      rcases hev with h | rfl
      · exact hproto_le ev h
      · exact Nat.le_refl _
    have hne1 : ended (proj tr1) = false := by
      rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user]
      unfold ended at hne ⊢; rw [withPrefix_snoc, List.any_append]; simp [hne]
    have hnrst1 : awaitingRstClose (proj tr1) = false := by
      rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user]
      unfold awaitingRstClose at hnrst ⊢
      have hlr : lastRxTx (proj tr ++ [Event.closeRequested t]) = lastRxTx (proj tr) := by
        unfold lastRxTx; rw [List.filter_append]; simp
      rw [hlr]; exact hnrst
    have hnpab1 : pendingAbort a (proj tr1) = false := by
      rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user]
      unfold pendingAbort; simp
    have hpf1 : peerFinSeq a (proj tr1) = peerFinSeq a (proj tr) := by
      rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user]
      unfold peerFinSeq receiveState
      rw [withPrefix_snoc, List.foldl_append]; rfl
    have hof1 : ourFinSeq (proj tr1) = ourFinSeq (proj tr) := by
      rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user]
      unfold ourFinSeq; rw [TcpLayerTopCloseUserRfc.txs_snoc_closeRequested]
    have hofa1 : ourFinAcked a (proj tr1) = ourFinAcked a (proj tr) := by
      rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user]
      unfold ourFinAcked
      rw [TcpLayerTopCloseUserRfc.sndState_snoc_closeRequested]
      have : ourFinSeq (proj tr ++ [Event.closeRequested t]) = ourFinSeq (proj tr) := by
        unfold ourFinSeq; rw [TcpLayerTopCloseUserRfc.txs_snoc_closeRequested]
      rw [this]
    have htw_la : timeWait a (proj tr1) = false ∧ lastAck a (proj tr1) = false := by
      unfold timeWait at hntw ⊢
      unfold lastAck at hnla ⊢
      unfold activeClose at hntw hnla ⊢
      rw [hof1, hofa1, hpf1, TcpLayerTopCloseUserRfc.proj_snoc_close_user, withPrefix_snoc, List.find?_append]
      split at hntw
      · rename_i pe hpe
        rw [hpe] at hnla ⊢
        simpa using And.intro hntw hnla
      · rename_i hnone
        rw [hnone] at hnla ⊢
        have hof_none : ourFinSeq (proj tr) = none := by
          unfold ourFinSeq
          have hnil : (txs (proj tr)).find? (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) = none := by
            rw [List.find?_eq_none]
            intro x hx
            obtain ⟨ev, hev, htx⟩ := List.mem_filterMap.mp hx
            cases ev with
            | sent x0 =>
              simp only [Event.tx?, Option.some.injEq] at htx; subst htx
              have hex_wp : ∃ pre, (pre, Event.sent x0) ∈ withPrefix (proj tr) := by
                suffices ∀ (xs acc : List Event), Event.sent x0 ∈ xs →
                    ∃ pre, (pre, Event.sent x0) ∈ withPrefixAux acc xs from this (proj tr) [] hev
                intro xs
                induction xs with
                | nil => intro _ h; cases h
                | cons y ys ih =>
                  intro acc hmem
                  rw [List.mem_cons] at hmem
                  rcases hmem with rfl | hys
                  · exact ⟨acc, List.mem_cons_self ..⟩
                  · obtain ⟨pre, hpre⟩ := ih (acc ++ [y]) hys
                    exact ⟨pre, List.mem_cons_of_mem _ hpre⟩
              obtain ⟨pre, hmem⟩ := hex_wp
              have := List.find?_eq_none.mp hnone (pre, .sent x0) hmem
              simpa using this
            | _ => simp [Event.tx?] at htx
          simp [hnil]
        refine ⟨?_, ?_⟩
        · simp only [Option.none_or, List.find?_cons_of_pos, Bool.and_eq_false_iff]
          cases peerFinSeq a (proj tr) <;> simp
        · simp [hof_none]
    have hnla1 : lastAck a (proj tr1) = false := htw_la.2
    have hntw1 : timeWait a (proj tr1) = false := htw_la.1
    have hph1 : phase a (proj tr1) = .start ∨ phase a (proj tr1) = .synSent := by
      have heq : phase a (proj tr1) = phase a (proj tr) := by
        rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user]
        unfold phase established peerSyn ourFinSeq ourSyns
        rw [TcpLayerTopCloseUserRfc.txs_snoc_closeRequested,
          TcpLayerTopCloseUserRfc.rxs_snoc_closeRequested,
          TcpLayerTopCloseUserRfc.sndState_snoc_closeRequested]
      rw [heq]; exact hph
    exact validTraceUntimed_snoc_closed cfgOf secret net tolPpm a (proj tr1) t .userClose
      hvalid1 hproto_le1 hne1 hnrst1 (fun h => by rw [hnpab1] at h; cases h)
      (fun h _ => by rw [hnla1] at h; cases h) (fun h _ => by rw [hntw1] at h; cases h) hph1
  have hpre1 : ∀ i ti, i < tr.length → tr1[i]? = some (.user ti .close) →
      connectionLive a (tr1.take i) reopened = true →
      (phase a (proj (tr1.take i)) = .start ∨ phase a (proj (tr1.take i)) = .synSent) →
      i + 1 < tr1.length ∧ (0 < queued a (tr1.take i) → i + 2 < tr1.length) := by
    intro i ti hi hat hlv hp
    rw [getElem?_snoc_lt hi] at hat
    rw [take_snoc_le tr _ (by omega)] at hlv hp ⊢
    obtain ⟨h1, h2⟩ := hno.2.2.2.2.1 i ti hat hlv hp
    simp only [tr1, List.length_append, List.length_singleton]
    exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
  have hre2 : ∀ j < tr1.length, (∀ t0, tr1[j]? ≠ some (.wire (.closed t0 .userClose))) →
      reactionEnd tr2 j = reactionEnd tr1 j := fun j hj _ =>
    reactionEnd_snoc_nonReaction tr1 (.wire (.closed t .userClose)) rfl hj
  -- Step 2: tr2 = tr1 ++ [.wire (.closed t .userClose)]
  have htr2 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened :=
    endpoint_snoc_close_early_core cfgOf secret net tolPpm cfg a tr1 reopened t
      (.wire (.closed t .userClose)) (Or.inr (Or.inl rfl)) htr1 hno_other1 htime1 hvalid2
      hre2
      (fun h => by cases h)
      (fun _ => ⟨tr.length, by simp [tr1], by simp [tr1],
        by rw [take_snoc_le tr _ (le_refl _), List.take_length]; exact hlive, hpre1⟩)
      (fun h => by cases h) (fun h => by cases h)
      (fun _ => by simp [tr1, hnoabort, Entry.abortCall])
  have hno_other2 := noPending_other_snoc (cfg := cfg) (a := a) (tr := tr1)
    (e := .wire (.closed t .userClose)) hre2 (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ hc h => by rcases hc with rfl | rfl <;> cases h) hno_other1
  refine ⟨htr1, htr2, ?_, ?_⟩
  · -- NoPendingEndpointObligations on tr2 when `queued a tr = 0`
    intro hq0
    refine ⟨hno_other2.1, hno_other2.2.1, hno_other2.2.2.1, hno_other2.2.2.2.1, ?_,
      hno_other2.2.2.2.2.1, hno_other2.2.2.2.2.2.1, hno_other2.2.2.2.2.2.2.1,
      hno_other2.2.2.2.2.2.2.2.1, hno_other2.2.2.2.2.2.2.2.2.1,
      hno_other2.2.2.2.2.2.2.2.2.2.1, hno_other2.2.2.2.2.2.2.2.2.2.2⟩
    intro i ti hi hlv hp
    have hilt1 : i < tr1.length := lt_of_getElem?_snoc_ne hi (by intro h; cases h)
    rw [getElem?_snoc_lt hilt1] at hi
    rw [take_snoc_le tr1 _ (by omega)] at hlv hp ⊢
    by_cases hilt : i < tr.length
    · obtain ⟨h1, h2⟩ := hpre1 i ti hilt hi hlv hp
      simp only [tr2, List.length_append, List.length_singleton]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · have hieq : i = tr.length := by simp [tr1] at hilt1; omega
      subst hieq
      refine ⟨by simp [tr2, tr1], fun hq => ?_⟩
      rw [take_snoc_le tr _ (le_refl _), List.take_length, hq0] at hq
      omega
  · -- Step 3: tr3 = tr2 ++ [.report t .closing] when `0 < queued a tr`
    intro hqpos
    have htime2 : ∀ x ∈ tr2, x.time ≤ t := by
      intro x hx; rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact htime1 x h
      · exact Nat.le_refl _
    have hpre2 : ∀ i ti, i < tr.length → tr2[i]? = some (.user ti .close) →
        connectionLive a (tr2.take i) reopened = true →
        (phase a (proj (tr2.take i)) = .start ∨ phase a (proj (tr2.take i)) = .synSent) →
        i + 1 < tr2.length ∧ (0 < queued a (tr2.take i) → i + 2 < tr2.length) := by
      intro i ti hi hat hlv hp
      have hi1 : i < tr1.length := by simp [tr1]; omega
      rw [getElem?_snoc_lt hi1] at hat
      rw [take_snoc_le tr1 _ (by omega)] at hlv hp ⊢
      obtain ⟨h1, h2⟩ := hpre1 i ti hi hat hlv hp
      simp only [tr2, List.length_append, List.length_singleton]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    have hre3 : ∀ j < tr2.length, (∀ t0, tr2[j]? ≠ some (.wire (.closed t0 .userClose))) →
        reactionEnd tr3 j = reactionEnd tr2 j := by
      intro j hj hne_uc
      have hj1 : j < tr1.length := by
        by_contra hge
        have hjeq : j = tr1.length := by simp [tr2] at hj; omega
        subst hjeq
        exact hne_uc t (by simp [tr2])
      exact reactionEnd_snoc_of_last_nonReaction tr1 (.wire (.closed t .userClose)) (.report t .closing) rfl hj1
    have htr3 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr3 reopened :=
      endpoint_snoc_close_early_core cfgOf secret net tolPpm cfg a tr2 reopened t
        (.report t .closing) (Or.inr (Or.inr rfl)) htr2 hno_other2 htime2
        (by rw [proj_snoc_report]; exact hvalid2)
        hre3
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        (fun _ => ⟨tr.length, by simp [tr2, tr1],
          by rw [getElem?_snoc_lt (by simp [tr1])]; simp [tr1],
          by simp [tr2, tr1],
          by rw [take_snoc_le tr1 _ (by simp [tr1]), take_snoc_le tr _ (le_refl _), List.take_length]; exact hph,
          by rw [take_snoc_le tr1 _ (by simp [tr1]), take_snoc_le tr _ (le_refl _), List.take_length]; exact hqpos,
          hpre2⟩)
        (fun h => by cases h)
    have hno_other3 := noPending_other_snoc (cfg := cfg) (a := a) (tr := tr2)
      (e := .report t .closing) hre3 (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ _ h => by cases h) hno_other2
    refine ⟨htr3, hno_other3.1, hno_other3.2.1, hno_other3.2.2.1, hno_other3.2.2.2.1, ?_,
      hno_other3.2.2.2.2.1, hno_other3.2.2.2.2.2.1, hno_other3.2.2.2.2.2.2.1,
      hno_other3.2.2.2.2.2.2.2.1, hno_other3.2.2.2.2.2.2.2.2.1,
      hno_other3.2.2.2.2.2.2.2.2.2.1, hno_other3.2.2.2.2.2.2.2.2.2.2⟩
    intro i ti hi hlv hp
    have hilt2 : i < tr2.length := lt_of_getElem?_snoc_ne hi (by intro h; cases h)
    rw [getElem?_snoc_lt hilt2] at hi
    rw [take_snoc_le tr2 _ (by omega)] at hlv hp ⊢
    by_cases hilt : i < tr.length
    · obtain ⟨h1, h2⟩ := hpre2 i ti hilt hi hlv hp
      simp only [tr3, List.length_append, List.length_singleton]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · by_cases heq : i = tr.length
      · subst heq; simp only [tr3, tr2, tr1, List.length_append, List.length_singleton]; exact ⟨by omega, fun _ => by omega⟩
      · have heq1 : i = tr.length + 1 := by simp [tr2, tr1] at hilt2; omega
        subst heq1; simp [tr2, tr1] at hi

#print axioms TcpLayerTopCloseUserRfc2.endpoint_snoc_abort_sent
#print axioms TcpLayerTopCloseUserRfc2.endpoint_close_early_steps

end TcpLayerTopCloseUserRfc2
