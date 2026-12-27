import TcpProtoSpec.Endpoint
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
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
import TcpLayer.Lemmas.Stream.EmptySeqSpec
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


theorem endpointTraceUntimed_and_noPending_append_ka_abort_rst_tail     {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (srcPort dstPort : UInt16) (t : Nat)
    (ts : Option (UInt32 × UInt32) := none)
    (hka_cfg : (cfgOf secret).keepAliveAbortRst = true)
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (_ht : ∀ x ∈ tr, x.time ≤ t)
    (hne : ended (proj tr) = false)
    (_hnrst : awaitingRstClose (proj tr) = false)
    (_hnpab : pendingAbort a (proj tr) = false)
    (_hno_owed_rst : ∀ o, Reply.rst o ∉ owedReplies a (proj tr))
    (_hnla : lastAck a (proj tr) = false)
    (_hntw : timeWait a (proj tr) = false)
    (_habMay : abortMayRst a (proj tr) = true)
    (heo : earliestOutstanding a (proj tr) = none)
    (hka_on : (keepAliveNow cfg tr).1 = true)
    (hut_none : userTimeoutNow tr = none)
    (hprobes : 2 ≤ keepAlivesUnanswered a (proj tr))
    (hrto_elapsed : ∀ tk, lastKeepAliveTime a (proj tr) = some tk →
      (tk : Rat) + (rtoAfter cfg.rto a tr).rto ≤ (t : Rat))
    (_hports : ∀ pe ∈ (proj tr).filterMap (fun ev => match ev with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
        | _ => none),
      pe = (srcPort, dstPort))
    (_hlocal : (∀ y n, Entry.sent y n ∈ tr → n.localAddress = net.localAddress) ∧
              (∀ y n, Entry.received y n ∈ tr → n.localAddress = net.localAddress))
    (_hts_val : ∀ tv te, ts = some (tv, te) → tv = (cfgOf secret).tsValue net srcPort dstPort t)
    (_hts_clk : ts.isSome = true → TsClockOk (cfgOf secret).clock tolPpm (bytesSent (proj tr)) mslMs)
    (_hpl_ts : ts.isSome = true → 32 ≤ pathLimit ((cfgOf secret).pathVersion net.version) (proj tr)) :
    let tx := abortRstTx net srcPort dstPort (emptySeq a (proj tr)) t ts
    let more := abortRstMore net cfg tr
    let tr' := tr ++ [.keepAliveExpired t, .sent tx more, .wire (.closed t .abort), .report t .aborted]
    (AbortCloseOk net (cfgOf secret) a tr' (if (cfgOf secret).keepAliveAbortRst then some cfg else none) ∧
      RefusedOk net a tr' reopened ∧ CloseCallOk a tr' reopened ∧
      LossDetectedOk a tr' ∧ SynRequiresOpenOk a tr' reopened ∧ UserTimeoutOk a tr' ∧ ReportSoundOk cfg a tr' ∧
      TimestampOfferOkWith offer a tr' reopened ∧
      ChallengeThrottleOk (cfgOf secret) cfg a tr' ∧
      IsnClockDrivenOkWith handed cookie net (cfgOf secret) a tr' reopened ∧
      OrphanCloseOk cfg a tr') ∧
    NoPendingEndpointObligations cfg a tr' reopened (cookie := cookie) := by
  intro tx more tr'
  let es : List (Entry M) := [.keepAliveExpired t, .sent tx more, .wire (.closed t .abort), .report t .aborted]
  have htr'_eq : tr' = tr ++ es := rfl
  have htxf := abortRstTx_fields net srcPort dstPort (emptySeq a (proj tr)) t ts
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
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
            exact htxf.2.2.1.trans (TcpLayerTopEmptySeq.emptySeq_of_none_outstanding heo)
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
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hck hss honce hout hsamp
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


end TcpLayerTopTimersCloseRfc
