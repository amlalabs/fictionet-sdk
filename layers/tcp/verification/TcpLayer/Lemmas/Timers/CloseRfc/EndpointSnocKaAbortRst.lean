import TcpProtoSpec.Endpoint
import RfcFormTcpHost
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Close.User.Rfc2.RangeFilterSnoc
import TcpLayer.Lemmas.Close.User.Rfc.EndpointSnocUserOrAbortClose
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose

open TcpProtoSpec
open TcpLayerTopHandshakeReclaim (withPrefix_snoc rxs_snoc_closed txs_snoc_closed
  sndState_snoc_closed owedReplies_snoc_closed ended_snoc_closed pendingAbort_snoc_closed
  bytesSent_snoc_closed ourSyns_snoc_closed acksSpent_snoc_closed timesOk_snoc agreedOk_snoc_closed
  agreedOk_of_validTraceUntimed entry_time_le_of_proj)
open TcpLayerTopTimersUserTimeout (inResponse_append_of_lt inResponse_append_next)
open TcpLayerTopCloseUserRfc (abortRstTx abortRstTx_fields abortRstTx_pendingAbort
  validTraceUntimed_snoc_abort_rst)
open TcpLayerTopCloseUserRfc2 (abortRstMore)

set_option autoImplicit false

namespace TcpLayerTopTimersCloseRfc

/-! # Pure-RFC preservation for the keep-alive probe-limit abort burst

Appending `[.keepAliveExpired t, .sent tx more, .wire (.closed t .abort), .report t .aborted]`
on a synchronized connection whose keep-alive probe limit elapsed without a
user timeout preserves `EndpointTraceUntimed` and `NoPendingEndpointObligations`
and establishes the closing-record invariants (`ended`, `owedReplies = []`,
`pendingAbort = false`, `RetransmittedOnExpiry`, `ActiveOpenSentOk`).
-/

private theorem returnRoutes_append_ka {M : Type} (tr : List (Entry M)) (t : Nat) :
    returnRoutes (tr ++ [.keepAliveExpired t]) = returnRoutes tr := by
  unfold returnRoutes
  rw [List.filterMap_append]
  simp

private theorem openedPassively_append_ka {M : Type} (tr : List (Entry M)) (t : Nat) :
    openedPassively (tr ++ [.keepAliveExpired t]) = openedPassively tr := by
  unfold openedPassively
  rw [lastCall_append]
  rfl

private theorem userRoute_append_ka {M : Type} (tr : List (Entry M)) (t : Nat) :
    userRoute (tr ++ [.keepAliveExpired t]) = userRoute tr := by
  unfold userRoute
  rw [lastCall_append]
  rfl

private theorem ttlNow_append_ka {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    ttlNow cfg (tr ++ [.keepAliveExpired t]) = ttlNow cfg tr := by
  unfold ttlNow settingsNow
  rw [Settings.read_append]
  rfl

theorem endpointTraceUntimed_and_noPending_append_ka_abort_rst     {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (srcPort dstPort : UInt16) (t : Nat)
    (ts : Option (UInt32 × UInt32) := none)
    (hka_cfg : (cfgOf secret).keepAliveAbortRst = true)
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hnpab : pendingAbort a (proj tr) = false)
    (hno_owed_rst : ∀ o, Reply.rst o ∉ owedReplies a (proj tr))
    (hnla : lastAck a (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (habMay : abortMayRst a (proj tr) = true)
    (heo : earliestOutstanding a (proj tr) = none)
    (hka_on : (keepAliveNow cfg tr).1 = true)
    (hut_none : userTimeoutNow tr = none)
    (hprobes : 2 ≤ keepAlivesUnanswered a (proj tr))
    (hrto_elapsed : ∀ tk, lastKeepAliveTime a (proj tr) = some tk →
      (tk : Rat) + (rtoAfter cfg.rto a tr).rto ≤ (t : Rat))
    (hports : ∀ pe ∈ (proj tr).filterMap (fun ev => match ev with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
        | _ => none),
      pe = (srcPort, dstPort))
    (hlocal : (∀ y n, Entry.sent y n ∈ tr → n.localAddress = net.localAddress) ∧
              (∀ y n, Entry.received y n ∈ tr → n.localAddress = net.localAddress))
    (hts_val : ∀ tv te, ts = some (tv, te) → tv = (cfgOf secret).tsValue net srcPort dstPort t)
    (hts_clk : ts.isSome = true → TsClockOk (cfgOf secret).clock tolPpm (bytesSent (proj tr)) mslMs)
    (hpl_ts : ts.isSome = true → 32 ≤ pathLimit ((cfgOf secret).pathVersion net.version) (proj tr)) :
    let tx := abortRstTx net srcPort dstPort (sndState a (proj tr)).nxt t ts
    let more := abortRstMore net cfg tr
    let tr' := tr ++ [.keepAliveExpired t, .sent tx more, .wire (.closed t .abort), .report t .aborted]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr' reopened offer handed cookie ∧
    NoPendingEndpointObligations cfg a tr' reopened (cookie := cookie) ∧
    ended (proj tr') = true ∧
    owedReplies a (proj tr') = [] ∧
    pendingAbort a (proj tr') = false ∧
    RetransmittedOnExpiry a tr' ∧
    ActiveOpenSentOk net a tr' := by
  intro tx more tr'
  let es : List (Entry M) := [.keepAliveExpired t, .sent tx more, .wire (.closed t .abort), .report t .aborted]
  have htr'_eq : tr' = tr ++ es := rfl
  have htxf := abortRstTx_fields net srcPort dstPort (sndState a (proj tr)).nxt t ts
  have hrst : tx.seg.header.flags.rst = true := by rw [htxf.2.2.2.2.1]; decide
  have hsyn : tx.seg.header.flags.syn = false := by rw [htxf.2.2.2.2.1]; decide
  have hack : tx.seg.header.flags.ack = false := by rw [htxf.2.2.2.2.1]; decide
  have hfin : tx.seg.header.flags.fin = false := by rw [htxf.2.2.2.2.1]; decide
  have hss_false : ∀ p0, streamSend a p0 tx.seg = false := fun _ => by simp [streamSend, hrst]
  have hnew_zero : ∀ p0, newOctets a p0 tx.seg = 0 := fun p0 => by simp [newOctets, hss_false p0]
  have hka_false : ∀ st0, keepAliveForm st0 tx.seg = false := fun _ => by simp [keepAliveForm, hack]
  have hba_false : ∀ p0, bareAck a p0 tx.seg = false := fun _ => by simp [bareAck, hack]
  have hret_false : ∀ p0 y, retransmits a p0 tx.seg y = false := fun p0 _ => by simp [retransmits, hss_false p0]
  have his_false : tx.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hsyn]
  have hisa_false : tx.seg.isSynAck = false := by simp [Segment.isSynAck, hsyn]
  have hes_time : ∀ x ∈ es, x.time = t := by
    intro x hx
    simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  have hre_eq : ∀ {j : Nat}, j < tr.length → reactionEnd tr' j = reactionEnd tr j := fun {j} hj => by
    change reactionEnd (tr ++ es) j = reactionEnd tr j
    exact reactionEnd_append_of_head_nonReaction tr (.keepAliveExpired t)
      [.sent tx more, .wire (.closed t .abort), .report t .aborted] rfl hj
  have hrto_re_eq : ∀ {j : Nat}, j < tr.length → rtoAtReaction cfg.rto a tr' j = rtoAtReaction cfg.rto a tr j := fun {j} hj => by
    change rtoAtReaction cfg.rto a (tr ++ es) j = rtoAtReaction cfg.rto a tr j
    exact rtoAtReaction_append_of_head_nonReaction cfg.rto a tr (.keepAliveExpired t)
      [.sent tx more, .wire (.closed t .abort), .report t .aborted] rfl hj
  have hes_proj : List.filterMap Entry.event? es = [.sent tx, .closed t .abort] := rfl
  have hproj' : proj tr' = (proj tr ++ [.sent tx]) ++ [.closed t .abort] := by
    unfold proj
    rw [List.filterMap_append, hes_proj]
    simp [List.append_assoc]
  have htxs_eq : txs (proj tr') = txs (proj tr) ++ [tx] := by
    rw [hproj', txs_snoc_closed]
    simp [txs, List.filterMap_append, Event.tx?]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by
    rw [hproj', rxs_snoc_closed]
    simp [rxs, List.filterMap_append, Event.rx?]
  have hended' : ended (proj tr') = true := by
    rw [hproj']; exact ended_snoc_closed _ t .abort
  have howed' : owedReplies a (proj tr') = [] := by
    rw [hproj']; exact owedReplies_snoc_closed a _ t .abort
  have hpa' : pendingAbort a (proj tr') = false := by
    rw [hproj']; exact pendingAbort_snoc_closed a _ t .abort
  have hvalid1 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.sent tx]) :=
    validTraceUntimed_snoc_abort_rst cfgOf secret net tolPpm a (proj tr)
      srcPort dstPort t ts htr.2.2.2.2.1 (entry_time_le_of_proj ht) hne hnrst hnpab habMay
      (fun h => by rw [hnla] at h; cases h.1) (fun h => by rw [hntw] at h; cases h.1)
      hports hts_val hts_clk hpl_ts
  have hne1 : ended (proj tr ++ [.sent tx]) = false := by
    unfold ended at hne ⊢
    rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
    simp [hne, hnrst]
  have hnrst1 : awaitingRstClose (proj tr ++ [.sent tx]) = false := by
    unfold awaitingRstClose lastRxTx
    rw [List.filter_append]
    simp
  have hof_tx : ourFinSeq (proj tr ++ [.sent tx]) = ourFinSeq (proj tr) := by
    unfold ourFinSeq
    have htxs1 : txs (proj tr ++ [.sent tx]) = txs (proj tr) ++ [tx] := by
      simp [txs, List.filterMap_append, Event.tx?]
    rw [htxs1, List.find?_append]
    cases (txs (proj tr)).find? _ with
    | some _ => rfl
    | none =>
      have hnf : (tx.seg.header.flags.fin && !tx.seg.header.flags.rst) = false := by
        rw [htxf.2.2.2.2.1]; decide
      simp [hnf]
  have hac_tx : activeClose a (proj tr ++ [.sent tx]) = activeClose a (proj tr) := by
    unfold activeClose
    rw [withPrefix_snoc, List.find?_append]
    cases (withPrefix (proj tr)).find? _ with
    | some _ => rfl
    | none =>
      have hnf : (tx.seg.header.flags.fin && !tx.seg.header.flags.rst) = false := by
        rw [htxf.2.2.2.2.1]; decide
      simp [hnf]
  have hpfin_tx : peerFinSeq a (proj tr ++ [.sent tx]) = peerFinSeq a (proj tr) := by
    unfold peerFinSeq receiveState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases List.foldl (receiveStep a) none (withPrefix (proj tr)) <;> rfl
  have hsnd_tx : sndState a (proj tr ++ [.sent tx]) = sndState a (proj tr) := by
    unfold sndState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [sndStep, hrst]
  have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr') := by
    rw [hproj']
    refine TcpLayerTopCloseUserRfc.validTraceUntimed_snoc_closed cfgOf secret net tolPpm a
      (proj tr ++ [.sent tx]) t .abort hvalid1 ?_ hne1 hnrst1 (fun _ => rfl) ?_ ?_
      (fun _ => abortRstTx_pendingAbort a (proj tr) net srcPort dstPort (sndState a (proj tr)).nxt t ts hno_owed_rst)
    · intro ev hev
      rw [List.mem_append, List.mem_singleton] at hev
      rcases hev with hev | rfl
      · exact entry_time_le_of_proj ht ev hev
      · exact Nat.le_refl _
    · intro hla _
      exfalso
      unfold lastAck at hla hnla
      rw [hac_tx, hof_tx, hpfin_tx] at hla
      rw [hnla] at hla; cases hla
    · intro htw _
      exfalso
      unfold timeWait ourFinAcked at htw hntw
      rw [hac_tx, hof_tx, hpfin_tx, hsnd_tx] at htw
      rw [hntw] at htw; cases htw
  have hne_sent : ∀ y ∈ es, ∀ x m, y ≠ .sent x m → True := fun _ _ _ _ _ => trivial
  have _ := hne_sent
  have hne_pmtu : ∀ y ∈ es, ∀ t0 lim, y ≠ .wire (.pathMtuReduced t0 lim) := by
    intro y hy t0 lim; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp
  have hne_recv : ∀ y ∈ es, ∀ x m, y ≠ .received x m := by
    intro y hy x m; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp
  have hne_user : ∀ y ∈ es, ∀ t0 c, y ≠ .user t0 c := by
    intro y hy t0 c; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp
  have hne_ref : ∀ y ∈ es, ∀ t0 c er, y ≠ .refused t0 c er := by
    intro y hy t0 c er; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp
  have hne_tim : ∀ y ∈ es, ∀ t0, y ≠ .timerExpired t0 := by
    intro y hy t0; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp
  have hne_rtt : ∀ y ∈ es, ∀ t0 r, y ≠ .rtt t0 r := by
    intro y hy t0 r; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp
  have hne_cong : ∀ y ∈ es, ∀ t0 c, y ≠ .congestion t0 c := by
    intro y hy t0 c; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp
  have hne_cwnd : ∀ y ∈ es, ∀ t0, y ≠ .wire (.cwndReduced t0) := by
    intro y hy t0; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp
  have hne_icmp : ∀ y ∈ es, ∀ t0 ie, y ≠ .icmp t0 ie := by
    intro y hy t0 ie; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp
  have hne_loss : ∀ y ∈ es, ∀ t0 y0, y ≠ .lossDetected t0 y0 := by
    intro y hy t0 y0; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp
  have hne_cl_ab : ∀ y ∈ es, ∀ t0, y = .wire (.closed t0 .abort) → t0 = t := by
    intro y hy t0 h; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp at h; exact h.symm
  have hne_cl_to : ∀ y ∈ es, ∀ t0 c, (c = .timeout ∨ c = .toListenTimeout) → y ≠ .wire (.closed t0 c) := by
    intro y hy t0 c hc; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hc with rfl | rfl <;> (rcases hy with rfl | rfl | rfl | rfl <;> simp)
  have hne_cl_fin : ∀ y ∈ es, ∀ t0 c, (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff) → y ≠ .wire (.closed t0 c) := by
    intro y hy t0 c hc; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hc with rfl | rfl | rfl <;> (rcases hy with rfl | rfl | rfl | rfl <;> simp)
  have hne_cl_uc : ∀ y ∈ es, ∀ t0, y ≠ .wire (.closed t0 .userClose) := by
    intro y hy t0; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp
  have hsent_idx : ∀ k x m, tr'[k]? = some (.sent x m) → k < tr.length ∨ (k = tr.length + 1 ∧ x = tx ∧ m = more) := by
    intro k x m hk
    by_cases hklt : k < tr.length
    · exact Or.inl hklt
    · rw [List.getElem?_append_right (Nat.not_lt.mp hklt)] at hk
      rcases hsub : k - tr.length with _ | d
      · simp [hsub] at hk
      · rcases d with _ | d'
        · rw [hsub] at hk; simp at hk
          exact Or.inr ⟨by omega, hk.1.symm, hk.2.symm⟩
        · rcases d' with _ | d''
          · rw [hsub] at hk; simp at hk
          · rcases d'' with _ | _ <;> simp [hsub] at hk
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, ⟨hIcmp, hIcmpPmtu⟩, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  have hlen_lt : tr.length < tr'.length := by simp [tr']
  refine ⟨?_, ?_, hended', howed', hpa',
    (fun _ _ _ _ _ => Or.inr (Or.inr hended')),
    (fun _ _ _ _ _ _ _ => Or.inr hended')⟩
  -- Part 1: EndpointTraceUntimed
  · refine ⟨?_, ?_, hCfgV, hTsEq, hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with h | h
      · exact hShape x h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> trivial
    -- EntryTimesOk
    · intro i j hij x y hx hy
      by_cases hjlt : j < tr.length
      · rw [List.getElem?_append_left (by omega)] at hx
        rw [List.getElem?_append_left hjlt] at hy
        exact hTimes i j hij x y hx hy
      · rw [List.getElem?_append_right (Nat.not_lt.mp hjlt)] at hy
        have hyt : y.time = t := hes_time y (List.mem_of_getElem? hy)
        rw [hyt]
        by_cases hilt : i < tr.length
        · rw [List.getElem?_append_left hilt] at hx
          exact ht x (List.mem_of_getElem? hx)
        · rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hx
          rw [hes_time x (List.mem_of_getElem? hx)]
    -- RttClearOk
    · exact forall_prefixes_append hRttClear (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> trivial)
    -- RetransmitTimingOk
    · exact forall_prefixes_append hRetxTim (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · trivial
        · intro _ y hy; simp [hret_false _ y] at hy
        · trivial
        · trivial)
    -- TimeoutResendOk
    · intro i j t0 hij hi hout
      dsimp only
      intro x m hj hsack hmid hlt hdata hretx z hz
      have hilt : i < tr.length := lt_of_getElem?_append_ne hi (fun w hw => hne_tim w hw t0)
      rcases hsent_idx j x m hj with hjlt | ⟨rfl, rfl, rfl⟩
      · rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hout hsack
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hlt
        rw [List.take_append_of_le_length (by omega)] at hretx hz
        have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
            r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
          hmid k hik hkj r m' (by rwa [List.getElem?_append_left (by omega)])
        obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
          hTimResend i j t0 hij hi hout x m hj hsack hmid' hlt hdata hretx z hz
        exact ⟨k, y, n, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], hocc⟩
      · simp [retransmits, hss_false] at hretx
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_append_ne hk (fun w hw => hne_rtt w hw tk r)
      rw [List.getElem?_append_left hklt] at hk
      obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, x, m, hjk, by rwa [List.take_append_of_le_length (by omega)],
        by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
      · exact Or.inl ⟨i, s, n, hij, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)], hr,
          by rwa [List.take_append_of_le_length (by omega)]⟩
      · exact Or.inr ⟨by rwa [List.take_append_of_le_length (by omega)], hticks⟩
    -- RttPerRttOk
    · intro i j s n x m hij _ hi hj hck hss honce hout hsampling
      have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_recv w hw x m)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss honce
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr es i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj (Or.inl rfl) hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [hre_eq hjlt], tk, r, by rwa [List.getElem?_append_left hklt]⟩
    -- R1Ok
    · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid
      rcases hsent_idx j z n hj with hjlt | ⟨rfl, rfl, rfl⟩
      · have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hss1
        rw [List.take_append_of_le_length (by omega)] at hss2 hnsa hreach hpa
        have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
            streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
          fun k hik hkj w o hk hsw =>
            hmid k hik hkj w o (by rwa [List.getElem?_append_left (by omega)])
              (by rwa [List.take_append_of_le_length (by omega)])
        obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid'
        refine ⟨⟨k1, t1, h1a, h1b, by rwa [List.getElem?_append_left (by omega)]⟩,
          r1Report_of_take_eq (List.take_append_of_le_length (Nat.le_of_lt hjlt)).symm hrep⟩
      · simp [hss_false] at hss2
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout hsa r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_, ?_⟩
      · rcases hsent_idx j z n hj with hjlt | ⟨rfl, rfl, rfl⟩
        · rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hss hout hsa hr2 ⊢
          exact hR2.1 j z n hj hss y hocc hout hsa r2 hr2
        · simp [hss_false] at hss
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_tim w hw ti)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2.1 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hp, hk⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt],
            Or.inl (by rwa [List.getElem?_append_left hklt])⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          refine ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt], Or.inr ⟨?_, ?_⟩⟩
          · rw [List.take_append_of_le_length (by omega)]; exact hp
          · rwa [List.getElem?_append_left hklt]
      · exact forall_prefixes_append hR2.2.2 (fun pre e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl <;> try trivial
          exact Replies.retryAckThreshold_of_nonStream (hss_false _))
    -- TimeoutCloseOk
    · intro i ti c hc hi
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_cl_to w hw ti c hc)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)]
      rcases hTimClose i ti c hc hi with
        ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
      · have hjlt : j < i := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_append_of_lt tr es hilt],
          by rwa [List.getElem?_append_left (by omega)], ?_⟩
        rw [List.take_append_of_le_length (by omega)]
        exact ⟨hpa, heo, hr2, hreach, hsyn⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    -- KeepAliveOk
    · exact forall_prefixes_append hKeepAlive (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · trivial
        · intro hka; simp [hka_false] at hka
        · trivial
        · trivial)
    -- CongestionRecordsOk
    · refine ⟨forall_prefixes_append hCongRec.1 (fun pre e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl <;> trivial),
        fun i ti hi hest hcs heo hprobe j x m hij hj hss hdata => ?_,
        fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
        fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_tim w hw ti)
        rcases hsent_idx j x m hj with hjlt | ⟨rfl, rfl, rfl⟩
        · rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hest hcs heo hprobe
          rw [List.take_append_of_le_length (by omega)] at hss
          obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
            hCongRec.2.1 i ti hi hest hcs heo hprobe j x m hij hj hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)], hcwnd,
            fun hnr0 => by rw [List.take_append_of_le_length (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
        · simp [hss_false] at hss
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
        rcases hsent_idx j s n hj with hjlt | ⟨rfl, rfl, rfl⟩
        · rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hacks hrec hlep hpc
          rw [List.take_append_of_le_length (by omega)] at hss
          obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
            hCongRec.2.2.1 i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)], hle⟩
        · simp [hss_false] at hss
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_pmtu w hw ti lim)
        rcases hsent_idx j s n hj with hjlt | ⟨rfl, rfl, rfl⟩
        · rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hpc hss
          rw [List.take_append_of_le_length (by omega : i + 1 ≤ tr.length)] at hcap
          obtain ⟨k, tk, cv, hik, hkj, hk⟩ :=
            hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
        · simp [hss_false] at hss
    -- CaPerRttOk
    · intro i j s n x m hij hi hj hss hout
      have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_recv w hw x m)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss
      rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
      have hre := hre_eq hjlt
      have hre_le : reactionEnd tr j ≤ tr.length := reactionEnd_le_length_local tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      dsimp only
      rw [hre, maxSmssInRange_append_lt tr es hhi_lt]
      simp only [tr', List.length_append]
      rw [range_filter_append_none tr.length es.length _ (fun k h1 _ => by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x m hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
    -- CwndBoundOk
    · exact forall_prefixes_append hCwndBnd (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · trivial
        · intro hss; simp [hss_false] at hss
        · trivial
        · trivial)
    -- EceTimerOk
    · refine ⟨fun i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
        rcases hsent_idx j s n hj with hjlt | ⟨rfl, rfl, rfl⟩
        · rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hmay hred hcv
          rw [List.take_append_of_le_length (by omega)] at hnew
          obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
            hEceTim.1 i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
            by rwa [hrto_re_eq hilt]⟩
        · rw [hnew_zero] at hnew; cases hnew
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hmay hred hcv
        rw [hrto_re_eq hilt]
        have hklt : k < tr.length := by
          by_contra hge
          have hk_le : tr.length ≤ k := Nat.not_lt.mp hge
          obtain ⟨y, hy, heq⟩ := Option.bind_eq_some_iff.mp hk
          rw [List.getElem?_append_right hk_le] at hy
          have hm := List.mem_of_getElem? hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> cases heq
        rw [List.getElem?_append_left hklt] at hk
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' → e'.ecnHoldExpiry? = none :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [List.getElem?_append_left (by omega)])
        exact hEceTim.2 i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    -- EcnResponseOk
    · intro i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
      rcases hsent_idx j s n hj with hjlt | ⟨rfl, rfl, rfl⟩
      · rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hest hmay hcv hred
        rw [List.take_append_of_le_length (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
          hEcnResp i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
      · simp [hss_false] at hss
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp => ?_,
        fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_cong w hw ti cv)
        rcases hsent_idx j x m hj with hjlt | ⟨rfl, rfl, rfl⟩
        · rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hcv hrec hect
          rw [List.take_append_of_le_length (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
        · simp [newData, hrst] at hnd
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_tim w hw ti)
        rcases hsent_idx j x m hj with hjlt | ⟨rfl, rfl, rfl⟩
        · rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hest hect hflight hprobe
          rw [List.take_append_of_le_length (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
        · simp [newData, hrst] at hnd
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
        rcases hsent_idx j s n hj with hjlt | ⟨rfl, rfl, rfl⟩
        · rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hest hmay hect hcv hred
          rw [List.take_append_of_le_length (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hCwndRed.2.2.1 i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
        · simp [newData, hrst] at hnd
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_cwnd w hw ti)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [List.getElem?_append_left (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [List.getElem?_append_left (by omega)],
            by rwa [List.take_append_of_le_length (by omega)], hlt, by rwa [List.take_append_of_le_length (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [List.getElem?_append_left (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [List.getElem?_append_left (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rwa [List.getElem?_append_left (by omega)], h1, h2,
            by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
        rw [List.getElem?_append_left hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i x m hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt], by rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_cl_fin w hw ti cl hfin)
        rw [List.getElem?_append_left hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt], by rwa [List.getElem?_append_left hklt]⟩
    -- UrgentReportOk
    · intro i x m hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_eq hilt], by rwa [List.getElem?_append_left hklt], hn⟩
    -- SendUrgentOk
    · exact forall_prefixes_append hSendUrg (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · trivial
        · intro hrst'; rw [hrst] at hrst'; cases hrst'
        · trivial
        · trivial)
    -- WindowUpdateBackedOk
    · intro i x m hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      rcases hsent_idx i x m hi with hilt | ⟨rfl, rfl, rfl⟩
      · have hjlt : j < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hba hwu hall ⊢
        rw [List.take_append_of_le_length (by omega)]
        have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
            !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
          fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [List.getElem?_append_left (by omega)])
        exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
      · simp [hba_false] at hba
    -- UserCallsStateOk
    · exact forall_prefixes_append hUserState (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> trivial)
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn' => ?_⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_user w hw ti ci)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn' hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
          · rw [List.mem_append] at hx
            rcases hx with h | h
            · exact hs x m h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with h0 | h0 | h0 | h0 <;> try cases h0
              have hlo : (abortRstMore net cfg tr : SendMore).localAddress = net.localAddress := rfl
              rw [hlo, hla]
          · rw [List.mem_append] at hx
            rcases hx with h | h
            · exact hr x m h
            · exact absurd rfl (hne_recv _ h x m)
        · rcases hsent_idx j x m hj with hjlt | ⟨rfl, rfl, rfl⟩
          · rw [List.getElem?_append_left hjlt] at hj
            have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
                y.seg.header.flags.syn = false :=
              fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [List.getElem?_append_left (by omega)])
            obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn' hmid'
            exact ⟨k, sk, addr, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
              fun n hjn => haddr n (by rwa [List.getElem?_append_left hjlt] at hjn)⟩
          · rw [hsyn] at hsyn'; cases hsyn'
      · rcases hsent_idx j x m hj with hjlt | ⟨rfl, rfl, rfl⟩
        · have hilt : i < tr.length := by omega
          rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
          obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn'
          exact ⟨k, tk, l', b', r', hkj, by rwa [List.getElem?_append_left (by omega)]⟩
        · rw [his_false] at hsyn'; cases hsyn'
    -- PushOk
    · intro hnf; exact forall_prefixes_append (hPush hnf) (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · trivial
        · intro hn _
          rw [hnew_zero] at hn; cases hn
        · trivial
        · trivial)
    -- IcmpOk and IcmpPathMtuOk
    · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩, ?_⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> simp)
        rw [List.getElem?_append_left hilt] at hi
        exact hIcmp.1 i ti ci hi
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_icmp w hw ti ie)
        rw [List.getElem?_append_left hilt] at hi
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [List.take_append_of_le_length (by omega)] at hinf hron
          have hi1 : i + 1 < tr.length := hNoIcmp i ti ie hi hsoft hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [List.getElem?_append_left hi1]⟩
        · refine ⟨fun x m hk hrst' => ?_, fun tk hk => ?_⟩
          · rcases hsent_idx k x m hk with hklt | ⟨rfl, rfl, rfl⟩
            · have hi1 : i + 1 < tr.length := by omega
              rw [List.getElem?_append_left hklt] at hk
              rw [List.take_append_of_le_length (by omega)]
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [List.getElem?_append_left (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 x m hk hrst'
            · exfalso
              obtain ⟨t', r, hka⟩ := hrep tr.length (by omega) (by omega)
              have hka_eq : tr'[tr.length]? = some (.keepAliveExpired t) := by
                rw [List.getElem?_append_right (Nat.le_refl _)]; simp
              rw [hka_eq] at hka; cases hka
          · by_cases hklt : k < tr.length
            · have hi1 : i + 1 < tr.length := by omega
              rw [List.getElem?_append_left hklt] at hk
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [List.getElem?_append_left (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
            · exfalso
              have hk_le : tr.length ≤ k := Nat.not_lt.mp hklt
              rw [List.getElem?_append_right hk_le] at hk
              have hkt : k - tr.length = 2 := by
                rcases hsub : k - tr.length with _ | d
                · simp [hsub] at hk
                · rcases d with _ | d'
                  · simp [hsub] at hk
                  · rcases d' with _ | _ | d3
                    · rfl
                    · simp [hsub] at hk
                    · simp [hsub] at hk
              obtain ⟨t', r, hka⟩ := hrep tr.length (by omega) (by omega)
              have hka_eq : tr'[tr.length]? = some (.keepAliveExpired t) := by
                rw [List.getElem?_append_right (Nat.le_refl _)]; simp
              rw [hka_eq] at hka; cases hka
      · apply hIcmpPmtu.append_neutral es
        · intro i ti error entry
          exact hne_icmp _ (List.mem_of_getElem? entry) ti error rfl
        · intro i ti lim entry
          have member := List.mem_of_getElem? entry
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with h | h | h | h <;> cases h
    -- IpFieldsOk
    · intro pe hpe
      rw [prefixes_append, List.mem_append] at hpe
      rcases hpe with h | h
      · exact hIpFields pe h
      · simp only [prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · trivial
        · refine ⟨?_, ?_⟩
          · dsimp only [more, abortRstMore]
            rw [ttlNow_append_ka]
          · rw [userRoute_append_ka, openedPassively_append_ka, returnRoutes_append_ka]
            dsimp only [more, abortRstMore]
            cases userRoute tr with
            | some r => rfl
            | none =>
              intro _ hne_rr
              cases hrr : returnRoutes tr with
              | nil => exact absurd hrr hne_rr
              | cons r0 _ => exact ⟨r0, List.mem_cons_self, rfl⟩
        · trivial
        · trivial
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hmin hlen7 => ?_⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_loss w hw ti y)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_eq hilt], by rwa [List.getElem?_append_left hklt], hle⟩
      · have h0 : RecoveryRoundOk a (tr ++ [.keepAliveExpired t]) cfg.rto :=
          recoveryRoundOk_snoc_nonSend hLossRec.2.1 (by intro s n h; cases h)
        have h1 : RecoveryRoundOk a ((tr ++ [.keepAliveExpired t]) ++ [.sent tx more]) cfg.rto :=
          recoveryRoundOk_snoc_noStreamSend h0 (fun y n h => by
            obtain ⟨rfl, _⟩ := Entry.sent.inj h.symm
            exact hss_false _)
        have h2 : RecoveryRoundOk a (((tr ++ [.keepAliveExpired t]) ++ [.sent tx more]) ++ [.wire (.closed t .abort)]) cfg.rto :=
          recoveryRoundOk_snoc_nonSend h1 (by intro s n h; cases h)
        have h3 : RecoveryRoundOk a ((((tr ++ [.keepAliveExpired t]) ++ [.sent tx more]) ++ [.wire (.closed t .abort)]) ++ [.report t .aborted]) cfg.rto :=
          recoveryRoundOk_snoc_nonSend h2 (by intro s n h; cases h)
        simpa [tr', es, List.append_assoc] using h3
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_eq hilt], by rwa [List.getElem?_append_left hklt], hle⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
        have hklt := lt_of_getElem?_append_ne hk (fun w hw => hne_cong w hw tk cv)
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hklt] at hk
        rw [List.take_append_of_le_length (by omega)] at hrep
        rw [List.take_append_of_le_length (by omega)] at hcub hpc
        have hre_i := hre_eq hilt
        rw [hre_i] at hrek hmid
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' => reactionEnd tr i ≤ j → ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hjk e' hj
          have h0 := hmid j hij hjk e' (by rwa [List.getElem?_append_left (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hle pc' hpc'
            exact h0 hle pc' (by rwa [List.take_append_of_le_length (by omega)])
          | _ => exact h0
        exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_recv w hw x' m')
        have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
        have hi'lt : i' < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hi'lt] at hi'; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hrep
        rw [List.take_append_of_le_length (by omega)] at hss
        rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
        have hre_i := hre_eq hilt
        have hre := hre_eq hjlt
        have hre_le : reactionEnd tr j ≤ tr.length := reactionEnd_le_length_local tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre, hre_i] at hmid
        rw [hre]
        rw [maxSmssInRange_append_lt tr es hhi_lt]
        simp only [tr', List.length_append]
        rw [range_filter_append_none tr.length es.length _ (fun k h1 _ => by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' => reactionEnd tr i ≤ k → ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have h0 := hmid k hik hkh e' (by rwa [List.getElem?_append_left (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hle pc' hpc'
            exact h0 hle pc' (by rwa [List.take_append_of_le_length (by omega)])
          | _ => exact h0
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_loss w hw ti y)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [hre_eq hilt],
          by rwa [List.getElem?_append_left hklt], hpc, h1, h2, h3, h4⟩
      · rcases hsent_idx i s n hi with hilt | ⟨rfl, rfl, rfl⟩
        · rw [List.getElem?_append_left hilt] at hi
          rw [List.take_append_of_le_length (by omega)] at hss hep hmin
          have hm0 : minRttWindowCount a (tr ++ [.keepAliveExpired t]) i s.t r = minRttWindowCount a tr i s.t r :=
            minRttWindowCount_snoc_noStreamSend hilt (fun _ _ h => by cases h)
          have hm1 : minRttWindowCount a ((tr ++ [.keepAliveExpired t]) ++ [.sent tx more]) i s.t r =
              minRttWindowCount a (tr ++ [.keepAliveExpired t]) i s.t r :=
            minRttWindowCount_snoc_noStreamSend (by simp; omega) (fun s0 n0 h => by cases h; exact hss_false _)
          have hm2 : minRttWindowCount a (((tr ++ [.keepAliveExpired t]) ++ [.sent tx more]) ++ [.wire (.closed t .abort)]) i s.t r =
              minRttWindowCount a ((tr ++ [.keepAliveExpired t]) ++ [.sent tx more]) i s.t r :=
            minRttWindowCount_snoc_noStreamSend (by simp; omega) (fun _ _ h => by cases h)
          have hm3 : minRttWindowCount a ((((tr ++ [.keepAliveExpired t]) ++ [.sent tx more]) ++ [.wire (.closed t .abort)]) ++ [.report t .aborted]) i s.t r =
              minRttWindowCount a (((tr ++ [.keepAliveExpired t]) ++ [.sent tx more]) ++ [.wire (.closed t .abort)]) i s.t r :=
            minRttWindowCount_snoc_noStreamSend (by simp; omega) (fun _ _ h => by cases h)
          have hm_eq : minRttWindowCount a tr' i s.t r = minRttWindowCount a tr i s.t r := by
            have hsp : tr' = (((tr ++ [.keepAliveExpired t]) ++ [.sent tx more]) ++ [.wire (.closed t .abort)]) ++ [.report t .aborted] := by
              simp [tr', List.append_assoc]
            rw [hsp, hm3, hm2, hm1, hm0]
          rw [hm_eq]
          exact hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin hlen7
        · simp [hss_false] at hss
    -- LocalAddressOk
    · intro i j x m hij hj
      rcases hsent_idx j x m hj with hjlt | ⟨rfl, rfl, rfl⟩
      · have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hjlt] at hj
        obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
        exact ⟨fun y n hi => h1 y n (by rwa [List.getElem?_append_left hilt] at hi),
          fun y n hi => h2 y n (by rwa [List.getElem?_append_left hilt] at hi)⟩
      · by_cases hilt : i < tr.length
        · rw [List.getElem?_append_left hilt]
          refine ⟨fun y n hi => ?_, fun y n hi => ?_⟩
          · exact (hlocal.1 y n (List.mem_of_getElem? hi)).symm
          · exact (hlocal.2 y n (List.mem_of_getElem? hi)).symm
        · have heq : i = tr.length := by omega
          subst heq
          have he0 : tr'[tr.length]? = some (.keepAliveExpired t) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          refine ⟨?_, ?_⟩
          · intro y n h; rw [he0] at h; cases h
          · intro y n h; rw [he0] at h; cases h
    -- ReturnRouteFromOptionOk
    · intro x m hx
      rw [List.mem_append] at hx
      rcases hx with h | h
      · exact hRetRoute x m h
      · exact absurd rfl (hne_recv _ h x m)
    -- SendDataOk
    · exact forall_prefixes_append hSendData (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · trivial
        · intro hss; simp [hss_false] at hss
        · trivial
        · trivial)
    -- SendAfterCloseOk
    · exact forall_prefixes_append hSendAfter (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> trivial)
    -- FinAfterCloseOk
    · exact forall_prefixes_append hFinAfter (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · trivial
        · intro hfin'; rw [hfin] at hfin'; cases hfin'
        · trivial
        · trivial)
    -- AbortCallOk
    · exact forall_prefixes_append hAbortCall (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact fun _ => trivial
        · intro _; exact hrst
        · exact fun _ => rfl
        · exact fun _ => trivial)
    -- ReceiveDataOk
    · exact forall_prefixes_append hRecvData (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> trivial)
    -- AbortCloseOk
    · intro i ti hi
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        rcases hAbortClose i ti hi with
          ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
          ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩ | ⟨cfg', hcfg', hka⟩
        · exact Or.inl ⟨j, hji, tj, by rwa [List.getElem?_append_left (by omega)]⟩
        · exfalso
          have hcl_mem : Event.closed ti .abort ∈ proj tr :=
            List.mem_filterMap.mpr ⟨.wire (.closed ti .abort), List.mem_of_getElem? hi, rfl⟩
          obtain ⟨pre, hpre⟩ := TcpLayerTopDataRfcRx.mem_withPrefix_of_mem hcl_mem
          have hend_tr : ended (proj tr) = true := by
            unfold ended
            rw [List.any_eq_true]
            exact ⟨(pre, .closed ti .abort), hpre, rfl⟩
          rw [hne] at hend_tr; cases hend_tr
        · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [List.getElem?_append_left (by omega)], hhard,
            by rwa [List.take_append_of_le_length (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [List.getElem?_append_left (by omega)],
            by rwa [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [List.getElem?_append_left (by omega)]⟩))))
        · have hjl := TcpProtoSpec.lt_of_inResponse hji
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,
            by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [List.getElem?_append_left (by omega)],
            by rwa [List.take_append_of_le_length (by omega)]⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cfg', hcfg',
            keepAliveAbortCause_append_right (hlt := by omega) hka⟩)))))
      · have hle : tr.length ≤ i := Nat.not_lt.mp hilt
        rw [List.getElem?_append_right hle] at hi
        have hieq : i = tr.length + 2 := by
          rcases hsub : i - tr.length with _ | d
          · simp [hsub] at hi
          · rcases d with _ | d'
            · simp [hsub] at hi
            · rcases d' with _ | d''
              · omega
              · rcases d'' with _ | _ <;> simp [hsub] at hi
        subst hieq
        have hsub2 : (tr.length + 2) - tr.length = 2 := by omega
        rw [hsub2] at hi
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Entry.wire.injEq, Event.closed.injEq] at hi
        obtain ⟨rfl, _⟩ := hi
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cfg, by simp [hka_cfg],
          tr.length, t, ?_, ?_, ?_⟩)))))
        · unfold inResponse
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
          refine ⟨by omega, fun j hj => ?_⟩
          by_cases hjt : j ≤ tr.length
          · exact Or.inl (by omega)
          · right
            have hjeq : j = tr.length + 1 := by omega
            subst hjeq
            rw [List.getElem?_append_right (by omega)]
            simp [Entry.input]
        · rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        · have htk : tr'.take tr.length = tr := List.take_append_of_le_length (Nat.le_refl _) ▸ List.take_length
          rw [htk]
          refine ⟨heo, hka_on, hut_none, hprobes, hrto_elapsed,
            tr.length + 1, tx, more, by omega, by omega, ?_, ?_, hrst, hack, hsyn, hfin, ?_⟩
          · unfold inResponse
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
            exact ⟨by omega, fun j hj => Or.inl (by omega)⟩
          · rw [List.getElem?_append_right (by omega)]; simp
          · have htk1 : tr'.take (tr.length + 1) = tr ++ [Entry.keepAliveExpired t] := by
              have hsp : tr' = (tr ++ [Entry.keepAliveExpired t]) ++ [.sent tx more, .wire (.closed t .abort), .report t .aborted] := by
                simp [tr', List.append_assoc]
              have hln : (tr ++ [Entry.keepAliveExpired t]).length = tr.length + 1 := by simp
              rw [hsp, List.take_append_of_le_length (by omega), ← hln, List.take_length]
            have hpr1 : proj (tr ++ [Entry.keepAliveExpired t]) = proj tr := by
              simp [proj, List.filterMap_append, Entry.event?]
            rw [htk1, hpr1]
            exact htxf.2.2.1
    -- RefusedOk
    · exact forall_prefixes_append hRefused (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> trivial)
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_cl_uc w hw ti)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_user w hw ti .close)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt], by rwa [List.getElem?_append_left hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt], by rwa [List.getElem?_append_left hklt]⟩
    -- LossDetectedOk
    · exact forall_prefixes_append hLossDet (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> trivial)
    -- SynRequiresOpenOk
    · exact forall_prefixes_append hSynReq (fun pre e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · trivial
        · intro his; simp [his_false] at his
        · trivial
        · trivial)
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_tim w hw ti)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hexp
        have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt], by rwa [List.getElem?_append_left hklt],
            fun j hij hjk x m => by rw [List.getElem?_append_left (by omega)]; exact hns j hij hjk x m⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt], by rwa [List.getElem?_append_left hklt]⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_cl_to w hw ti .timeout (Or.inl rfl))
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [List.getElem?_append_left hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_append_of_lt tr es hklt])
        · exact Or.inr ⟨j, te, hji, by rwa [List.getElem?_append_left (by omega)],
            by rwa [inResponse_append_of_lt tr es hilt], by rwa [inResponse_append_of_lt tr es hklt]⟩
    -- ReportSoundOk
    · intro i ti r hi
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        have hrs := hRepSound i ti r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, cl, hir, hj, hfin'⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tc, cl, by rwa [inResponse_append_of_lt tr es hilt],
            by rwa [List.getElem?_append_left (by omega)], hfin'⟩
        | aborted =>
          rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
            ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x, m, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)], hact⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)]⟩)
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)]⟩))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)]⟩)))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)]⟩)))
        | refused =>
          obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_append_of_lt tr es hilt],
            by rwa [List.getElem?_append_left (by omega)], hact,
            by rwa [List.take_append_of_le_length (by omega)]⟩
        | closing =>
          obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tu, by rwa [inResponse_append_of_lt tr es hilt],
            by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)],
            by rwa [List.take_append_of_le_length (by omega)]⟩
        | urgent n =>
          obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin', uOff, huo, hcu, hup, hn⟩ := hrs
          exact ⟨j, x, m, hji, by rwa [hre_eq (by omega)],
            by rwa [List.getElem?_append_left (by omega)], hact,
            by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)],
            uOff, by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)],
            by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, t0, ie, by rwa [inResponse_append_of_lt tr es hilt],
            by rwa [List.getElem?_append_left (by omega)], h1, h2, h3, h4,
            by rwa [List.take_append_of_le_length (by omega)]⟩
        | excessiveRetransmission =>
          rw [List.take_append_of_le_length (by omega)]; exact hrs
        | userTimeout =>
          rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, te, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
        | abandoned n =>
          rcases hrs with ⟨j, x, m, hir, hj, hact, hposq, hleq⟩ |
              ⟨j, tc, c, hir, hj, hc, hposq, hleq⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x, m, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)], hact,
              by rwa [List.take_append_of_le_length (by omega)],
              by rwa [List.take_append_of_le_length (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, c, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)], hc,
              by rwa [List.take_append_of_le_length (by omega)],
              by rwa [List.take_append_of_le_length (by omega)]⟩
      · have hle : tr.length ≤ i := Nat.not_lt.mp hilt
        rw [List.getElem?_append_right hle] at hi
        have hieq : i = tr.length + 3 := by
          rcases hsub : i - tr.length with _ | d
          · simp [hsub] at hi
          · rcases d with _ | d'
            · simp [hsub] at hi
            · rcases d' with _ | d''
              · simp [hsub] at hi
              · rcases d'' with _ | _
                · omega
                · simp [hsub] at hi
        subst hieq
        have hsub3 : (tr.length + 3) - tr.length = 3 := by omega
        rw [hsub3] at hi
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Entry.report.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        refine Or.inr (Or.inl ⟨tr.length + 2, t, ?_, ?_⟩)
        · unfold inResponse
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
          exact ⟨by omega, fun j hj => Or.inl (by omega)⟩
        · rw [List.getElem?_append_right (by omega)]; simp
    -- TimestampOfferOk
    · exact timestampOfferOkWith_append (fun e member => ⟨fun x m same => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl <;> try cases same
        exact hisa_false, fun x m same => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl <;> cases same⟩) hTsOffer
    -- ChallengeThrottleOk
    · exact TcpLayerTopTimersUserTimeout.property_append_of_snoc hChallenge
        (fun _ e member prior => ChallengeThrottleOk.snoc_nonReceive prior (fun x m same => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl <;> cases same))
    -- IsnClockDrivenOk
    · refine ⟨fun noHand ck => TcpLayerTopTimersUserTimeout.property_append_of_snoc
        (P := fun q => IsnClockDrivenOk net (cfgOf secret) a q reopened) (hIsn.1 noHand ck)
        (fun _ e member prior => by
          intro fresh pe hpe
          rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
          rcases hpe with old | rfl
          · exact prior fresh pe old
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl | rfl | rfl <;> try trivial
            intro hsyn'
            rw [hsyn] at hsyn'; cases hsyn'), ?_⟩
      exact hIsn.2.append (by simp)
  -- Part 2: NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x m hi hact
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
      rw [List.getElem?_append_left hilt] at hi
      have := hNoReset i x m hi hact; omega
    · intro i ti cl hi hfin'
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_cl_fin w hw ti cl hfin')
      rw [List.getElem?_append_left hilt] at hi
      have := hNoClosed i ti cl hi hfin'; omega
    · intro i x m hi hact
      dsimp only
      intro hest hfin' uOff huo hcu hup
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hfin' huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin' uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_eq hilt], by rwa [List.getElem?_append_left hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_icmp w hw ti ie)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hinf hron
      have := hNoIcmp i ti ie hi hsoft hinf hron; omega
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_user w hw ti .close)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo' r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_tim w hw ti)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at heo' hr2 hreach hpa
      have := hNoR2 i ti hi y heo' r2 hr2 hreach hpa; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_loss w hw ti y)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_eq hilt], by rwa [List.getElem?_append_left hklt], hle⟩
    · intro i x m hi hrep
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_eq hilt], by rwa [List.getElem?_append_left hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_loss w hw ti y)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [hre_eq hilt],
        by rwa [List.getElem?_append_left hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n x m hij hi hj hck hss honce hout hsampling
      have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_recv w hw x m)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss honce
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr es i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj (Or.inl rfl) hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [hre_eq hjlt], tk, r, by rwa [List.getElem?_append_left hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_tim w hw ti)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hexp
      have := hNoUtExp i ti hi hexp; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_cl_to w hw ti .timeout (Or.inl rfl))
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [List.getElem?_append_left hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_append_of_lt tr es hklt])
      · exact Or.inr ⟨j, te, hji, by rwa [List.getElem?_append_left (by omega)],
          by rwa [inResponse_append_of_lt tr es hilt], by rwa [inResponse_append_of_lt tr es hklt]⟩

#print axioms endpointTraceUntimed_and_noPending_append_ka_abort_rst

end TcpLayerTopTimersCloseRfc
