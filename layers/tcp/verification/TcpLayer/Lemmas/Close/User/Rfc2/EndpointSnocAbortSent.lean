import TcpProtoSpec.Progress
import TcpProtoSpec.WireRoundTrip
import RfcFormTcpHost
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Close.User.Rfc2.RangeFilterSnoc
import TcpLayer.Lemmas.Handshake.Reclaim.EndpointTraceUntimedAndNoPendingSnocReclaimOrAbort
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim TcpLayerTopCloseUserRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseUserRfc2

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
      ⟨hts_on, hticks⟩
    · exact Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr _ (by omega)], by rwa [take_snoc_le tr _ (by omega)], hr,
        by rwa [take_snoc_le tr _ (by omega)]⟩
    · exact Or.inr ⟨by rwa [take_snoc_le tr _ (by omega)], hticks⟩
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
  · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid
    by_cases hjlt : j < tr.length
    · have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr _ (by omega)] at hss1
      rw [take_snoc_le tr _ (by omega)] at hss2 hnsa hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
          streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
        fun k hik hkj w o hk hsw =>
          hmid k hik hkj w o (by rwa [getElem?_snoc_lt (by omega)])
            (by rwa [take_snoc_le tr _ (by omega)])
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ :=
        hR1 i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_snoc_lt (by omega)]⟩, r1Report_of_take_eq (take_snoc_le tr _ (Nat.le_of_lt hjlt)).symm hrep⟩
    · have hjeq : j = tr.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
      subst hjeq
      have hzn : (Entry.sent tx more : Entry M) = .sent z n := Option.some.inj (by simpa [tr'] using hj)
      cases hzn
      rw [take_snoc_le tr _ (le_refl _), List.take_length, hss_false] at hss2; cases hss2
  -- R2Ok
  · refine ⟨fun j z n hj hss y hocc hout hsa r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
    · by_cases hjlt : j < tr.length
      · rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr _ (by omega)] at hss hout hsa hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout hsa r2 hr2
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
      rcases hk with hk | ⟨hph, hk⟩
      · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)],
          Or.inl (by rwa [getElem?_snoc_lt hklt])⟩
      · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr _ (by omega)],
          Or.inr ⟨by rwa [take_snoc_le tr _ (by omega)],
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
      fun i ti hi hest hcs heo hprobe j x m hij hj hss hdata => ?_,
      fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
      fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
    · by_cases hjlt : j < tr.length
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr _ (by omega)] at hest hcs heo hprobe
        rw [take_snoc_le tr _ (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
          hCongRec.2.1 i ti hi hest hcs heo hprobe j x m hij hj hss hdata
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
    rw [TcpLayerAckStay.ackStay_append hjlt] at hout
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
      have hklt := ecnHoldExpiry_snoc_lt hk rfl
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
      rw [take_snoc_le tr _ (by omega)] at hecn hred hcn
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (e'.ecnHoldExpiry? = none) :=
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
      fun i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp => ?_,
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
        rw [take_snoc_le tr _ (by omega)] at hest hect hflight hprobe
        rw [take_snoc_le tr _ (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp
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
      fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hr hlen7 => ?_⟩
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
           | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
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
      rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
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
           | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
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
        refine Nat.le_trans (Nat.le_of_eq (minRttWindowCount_snoc_noStreamSend hilt ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hr hlen7)
        intro s0 n0 h0
        cases h0
        simp [hss_false]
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
  · apply forall_prefixes_snoc hSynReq
    intro initial
    rw [his_false] at initial
    cases initial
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
    | abandoned n =>
      rcases hrs with ⟨j, x, m, hir, hj, hact, hposq, hleq⟩ |
          ⟨j, tc, c, hir, hj, hc, hposq, hleq⟩
      · have hji := lt_of_inResponse' hir
        exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le tr _ (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr _ (by omega)],
          by rwa [take_snoc_le tr _ (by omega)]⟩
      · have hji := lt_of_inResponse' hir
        exact Or.inr ⟨j, tc, c, by rwa [inResponse_snoc_le tr _ (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hc,
          by rwa [take_snoc_le tr _ (by omega)],
          by rwa [take_snoc_le tr _ (by omega)]⟩
  · refine timestampOfferOk_snoc (fun x m h => ?_) (fun _ _ h => by cases h) hTsOffer
    obtain ⟨rfl, _⟩ := Entry.sent.inj h
    simp [Segment.isSynAck, hsyn]
  · exact hChallenge.snoc_nonReceive hne_recv
  · refine ⟨fun fresh => forall_prefixes_snoc (hIsn.1 fresh) ?_,
      hIsn.2.snoc (fun _ same => nomatch same)⟩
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

#print axioms TcpLayerTopCloseUserRfc2.endpoint_snoc_abort_sent
end TcpLayerTopCloseUserRfc2
