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
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose

open TcpProtoSpec
open TcpLayerTopHandshakeReclaim (withPrefix_snoc rxs_snoc_closed txs_snoc_closed
  sndState_snoc_closed owedReplies_snoc_closed ended_snoc_closed pendingAbort_snoc_closed
  bytesSent_snoc_closed ourSyns_snoc_closed acksSpent_snoc_closed timesOk_snoc agreedOk_snoc_closed
  agreedOk_of_validTraceUntimed)
open TcpLayerTopTimersUserTimeout (inResponse_append_of_lt inResponse_append_next
  userTimeoutExpiredAt_snoc_nonTxRx)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersCloseRfc

theorem endpointTraceUntimed_and_noPending_append_timer_close_tail
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (kind : TimerCloseKind)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (_ht : ∀ x ∈ tr, x.time ≤ t)
    (_hno_abort : tr.any Entry.abortCall = false)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ timerCloseEntries t kind)))
    (hcond : TimerCloseCond cfg a tr t kind) :
    let tr' := tr ++ timerCloseEntries t kind
    (AbortCloseOk net (cfgOf secret) a tr' (if (cfgOf secret).keepAliveAbortRst then some cfg else none) ∧
      RefusedOk net a tr' reopened ∧ CloseCallOk a tr' reopened ∧
      LossDetectedOk a tr' ∧ SynRequiresOpenOk a tr' reopened ∧ UserTimeoutOk a tr' ∧ ReportSoundOk cfg a tr' ∧
      TimestampOfferOkWith staleOffer a tr' reopened ∧
      ChallengeThrottleOk (cfgOf secret) cfg a tr' ∧
      IsnClockDrivenOkWith handedOff cookie net (cfgOf secret) a tr' reopened ∧
      OrphanCloseOk cfg a tr') ∧
    NoPendingEndpointObligations cfg a tr' reopened (cookie := cookie) := by
  let es : List (Entry M) := timerCloseEntries t kind
  let tr' : List (Entry M) := tr ++ es
  have hhead : ∃ e0 rest, es = e0 :: rest ∧ e0.isReaction = false := by
    cases kind
    · exact ⟨.wire (.closed t .timeWaitDone), [.report t .closedNormally], rfl, rfl⟩
    · exact ⟨.wire (.closed t .timeout), [.report t .userTimeout], rfl, rfl⟩
    · exact ⟨.wire (.closed t .timeout), [.report t .aborted], rfl, rfl⟩
    · exact ⟨.timerExpired t, [.wire (.closed t .timeout), .report t .aborted], rfl, rfl⟩
    · exact ⟨.timerExpired t, [.wire (.closed t .toListenTimeout)], rfl, rfl⟩
    · exact ⟨.orphanTimerExpired t, [.wire (.closed t .orphanExpired)], rfl, rfl⟩
  obtain ⟨e0, erest, hes_cons, he0_nr⟩ := hhead
  have hre_eq : ∀ {j : Nat}, j < tr.length → reactionEnd tr' j = reactionEnd tr j := fun {j} hj => by
    change reactionEnd (tr ++ es) j = reactionEnd tr j
    rw [hes_cons]
    exact reactionEnd_append_of_head_nonReaction tr e0 erest he0_nr hj
  have hrto_re_eq : ∀ {j : Nat}, j < tr.length → rtoAtReaction cfg.rto a tr' j = rtoAtReaction cfg.rto a tr j := fun {j} hj => by
    change rtoAtReaction cfg.rto a (tr ++ es) j = rtoAtReaction cfg.rto a tr j
    rw [hes_cons]
    exact rtoAtReaction_append_of_head_nonReaction cfg.rto a tr e0 erest he0_nr hj
  have hes_time : ∀ x ∈ es, x.time = t := by
    intro x hx; cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> rfl)
  have htxs_eq : txs (proj tr') = txs (proj tr) := by
    change txs (proj (tr ++ timerCloseEntries t kind)) = _
    rw [proj_timerCloseEntries, txs_snoc_closed]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by
    change rxs (proj (tr ++ timerCloseEntries t kind)) = _
    rw [proj_timerCloseEntries, rxs_snoc_closed]
  have hended' : ended (proj tr') = true := by
    change ended (proj (tr ++ timerCloseEntries t kind)) = true
    rw [proj_timerCloseEntries]
    exact ended_snoc_closed (proj tr) t (timerCloseCause kind)
  have howed' : owedReplies a (proj tr') = [] := by
    change owedReplies a (proj (tr ++ timerCloseEntries t kind)) = []
    rw [proj_timerCloseEntries]
    exact owedReplies_snoc_closed a (proj tr) t (timerCloseCause kind)
  have hpa' : pendingAbort a (proj tr') = false := by
    change pendingAbort a (proj (tr ++ timerCloseEntries t kind)) = false
    rw [proj_timerCloseEntries]
    exact pendingAbort_snoc_closed a (proj tr) t (timerCloseCause kind)
  have hne_sent : ∀ y ∈ es, ∀ x m, y ≠ .sent x m := by
    intro y hy x m; cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_recv : ∀ y ∈ es, ∀ x m, y ≠ .received x m := by
    intro y hy x m; cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_user : ∀ y ∈ es, ∀ t0 c, y ≠ .user t0 c := by
    intro y hy t0 c; cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_ref : ∀ y ∈ es, ∀ t0 c er, y ≠ .refused t0 c er := by
    intro y hy t0 c er; cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_rtt : ∀ y ∈ es, ∀ t0 r, y ≠ .rtt t0 r := by
    intro y hy t0 r; cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_cong : ∀ y ∈ es, ∀ t0 c, y ≠ .congestion t0 c := by
    intro y hy t0 c; cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_cwnd : ∀ y ∈ es, ∀ t0, y ≠ .wire (.cwndReduced t0) := by
    intro y hy t0; cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_icmp : ∀ y ∈ es, ∀ t0 ie, y ≠ .icmp t0 ie := by
    intro y hy t0 ie; cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_loss : ∀ y ∈ es, ∀ t0 x, y ≠ .lossDetected t0 x := by
    intro y hy t0 x; cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_cl_ab : ∀ y ∈ es, ∀ t0, y ≠ .wire (.closed t0 .abort) := by
    intro y hy t0; cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_cl_uc : ∀ y ∈ es, ∀ t0, y ≠ .wire (.closed t0 .userClose) := by
    intro y hy t0; cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have noNormalClose {ti : Nat} {cause : CloseCause} (other : kind ≠ .timeWaitDone)
      (member : Entry.wire (.closed ti cause) ∈ es)
      (normal : cause = .finished ∨ cause = .timeWaitDone ∨ cause = .handOff) : False := by
    rcases normal with rfl | rfl | rfl <;>
      cases kind <;> simp [es, timerCloseEntries, orphanCloseEntries] at other member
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
  have hlen_le : tr.length < (tr ++ timerCloseEntries t kind).length := by
    cases kind <;> simp [timerCloseEntries, orphanCloseEntries]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- AbortCloseOk
    · intro i ti hi
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_cl_ab w hw ti)
      rw [List.getElem?_append_left hilt] at hi
      rcases hAbortClose i ti hi with
        ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
        ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩ | ⟨cfg', hcfg', hka⟩
      · exact Or.inl ⟨j, hji, tj, by rwa [List.getElem?_append_left (by omega)]⟩
      · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [List.getElem?_append_left (by omega)], hrec,
          by rw [htxs_eq]; exact ht1, by rw [hrxs_eq]; exact hr1⟩)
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
    -- RefusedOk
    · exact forall_prefixes_append hRefused (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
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
    -- LossDetectedOk, SynRequiresOpenOk
    · exact forall_prefixes_append hLossDet (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    · exact forall_prefixes_append hSynReq (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    -- UserTimeoutOk (delegating to `TcpLayerTopTimersUserTimeout`!)
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · by_cases hilt : i < tr.length
        · rw [List.getElem?_append_left hilt] at hi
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
        · cases kind with
          | timeWaitDone | idleUserTimeout | idleKeepAlive | orphanExpired =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hm := List.mem_of_getElem? hi
            simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h <;> cases h
          | r2Timeout =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub0 : i - tr.length = 0 := by
              cases h : i - tr.length with
              | zero => rfl
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
                | succ d' =>
                  cases d' with
                  | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
                  | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
            have hieq : i = tr.length := by omega
            subst hieq
            simp only [es, timerCloseEntries, Nat.sub_self, List.getElem?_cons_zero,
              Option.some.injEq, Entry.timerExpired.injEq] at hi
            subst hi
            rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hcond.1] at hexp
            cases hexp
          | r2ToListen =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub0 : i - tr.length = 0 := by
              cases h : i - tr.length with
              | zero => rfl
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
            have hieq : i = tr.length := by omega
            subst hieq
            simp only [es, timerCloseEntries, Nat.sub_self, List.getElem?_cons_zero,
              Option.some.injEq, Entry.timerExpired.injEq] at hi
            subst hi
            rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hcond.1.1] at hexp
            cases hexp
      · by_cases hilt : i < tr.length
        · rw [List.getElem?_append_left hilt] at hi
          rw [List.take_append_of_le_length (by omega)] at hexp
          obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          refine ⟨k, tk, by rwa [List.getElem?_append_left hklt], ?_⟩
          rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
          · exact Or.inl (by rwa [inResponse_append_of_lt tr es hklt])
          · exact Or.inr ⟨j, te, hji, by rwa [List.getElem?_append_left (by omega)],
              by rwa [inResponse_append_of_lt tr es hilt], by rwa [inResponse_append_of_lt tr es hklt]⟩
        · cases kind with
          | timeWaitDone | orphanExpired =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hm := List.mem_of_getElem? hi
            simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h <;> cases h
          | idleUserTimeout =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub0 : i - tr.length = 0 := by
              cases h : i - tr.length with
              | zero => rfl
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
            have hieq : i = tr.length := by omega
            subst hieq
            refine ⟨tr.length + 1, t, ?_, Or.inl (inResponse_append_next tr _ _ [])⟩
            rw [List.getElem?_append_right (by omega)]; simp [es, timerCloseEntries, orphanCloseEntries]
          | idleKeepAlive =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub0 : i - tr.length = 0 := by
              cases h : i - tr.length with
              | zero => rfl
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
            have hieq : i = tr.length := by omega
            subst hieq
            rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hexp
            rw [TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_false_of_none_outstanding a tr ti hcond.1] at hexp
            cases hexp
          | r2Timeout =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub1 : i - tr.length = 1 := by
              cases h : i - tr.length with
              | zero => rw [h] at hi; simp [es, timerCloseEntries, orphanCloseEntries] at hi
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => rfl
                | succ d' =>
                  cases d' with
                  | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
                  | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
            have hieq : i = tr.length + 1 := by omega
            subst hieq
            rw [hsub1] at hi
            simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
            obtain ⟨rfl, _⟩ := hi
            rw [timerClose_proj_take_r2] at hexp
            rw [userTimeoutExpiredAt_snoc_nonTxRx a tr (.timerExpired t) t
              ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
               (fun _ h => by cases h), (fun _ h => by cases h)⟩
              (fun _ _ h => by cases h), hcond.1] at hexp
            cases hexp
          | r2ToListen =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub1 : i - tr.length = 1 := by
              cases h : i - tr.length with
              | zero => rw [h] at hi; simp [es, timerCloseEntries, orphanCloseEntries] at hi
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => rfl
                | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
            have hieq : i = tr.length + 1 := by omega
            subst hieq
            rw [hsub1] at hi
            simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
            obtain ⟨rfl, _⟩ := hi
            rw [timerClose_proj_take_r2ToListen] at hexp
            rw [userTimeoutExpiredAt_snoc_nonTxRx a tr (.timerExpired t) t
              ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
               (fun _ h => by cases h), (fun _ h => by cases h)⟩
              (fun _ _ h => by cases h), hcond.1.1] at hexp
            cases hexp
    -- ReportSoundOk
    · intro i ti r hi
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        have hrs := hRepSound i ti r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tc, cl, by rwa [inResponse_append_of_lt tr es hilt],
            by rwa [List.getElem?_append_left (by omega)], hfin⟩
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
          obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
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
      · cases kind with
        | timeWaitDone =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub1 : i - tr.length = 1 := by
            cases h : i - tr.length with
            | zero => rw [h] at hi; simp [es, timerCloseEntries, orphanCloseEntries] at hi
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => rfl
              | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
          have hieq : i = tr.length + 1 := by omega
          subst hieq; rw [hsub1] at hi
          simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact ⟨tr.length, t, .timeWaitDone, inResponse_append_next tr _ _ [],
            by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [es, timerCloseEntries, orphanCloseEntries], Or.inr (Or.inl rfl)⟩
        | idleUserTimeout =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub1 : i - tr.length = 1 := by
            cases h : i - tr.length with
            | zero => rw [h] at hi; simp [es, timerCloseEntries, orphanCloseEntries] at hi
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => rfl
              | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
          have hieq : i = tr.length + 1 := by omega
          subst hieq; rw [hsub1] at hi
          simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact Or.inr (TcpLayerTopTimersUserTimeout.reportSound_userTimeout_after_close hcond)
        | idleKeepAlive =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub1 : i - tr.length = 1 := by
            cases h : i - tr.length with
            | zero => rw [h] at hi; simp [es, timerCloseEntries, orphanCloseEntries] at hi
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => rfl
              | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
          have hieq : i = tr.length + 1 := by omega
          subst hieq; rw [hsub1] at hi
          simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact Or.inr (Or.inr (Or.inl ⟨tr.length, t, inResponse_append_next tr _ _ [],
            by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [es, timerCloseEntries, orphanCloseEntries]⟩))
        | r2Timeout =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub2 : i - tr.length = 2 := by
            cases h : i - tr.length with
            | zero => rw [h] at hi; simp [es, timerCloseEntries, orphanCloseEntries] at hi
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
              | succ d' =>
                cases d' with
                | zero => rfl
                | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
          have hieq : i = tr.length + 2 := by omega
          subst hieq; rw [hsub2] at hi
          simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact Or.inr (Or.inr (Or.inl ⟨tr.length + 1, t, inResponse_next tr' (tr.length + 1),
            by rw [List.getElem?_append_right (by omega)]; simp [es, timerCloseEntries, orphanCloseEntries]⟩))
        | r2ToListen | orphanExpired =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hm := List.mem_of_getElem? hi
          simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h <;> cases h
    · exact timestampOfferOkWith_append
        (fun e member => ⟨fun x m same => (hne_sent e member x m same).elim,
          hne_recv e member⟩) hTsOffer
    · exact TcpLayerTopTimersUserTimeout.property_append_of_snoc hChallenge
        (fun _ e member prior => ChallengeThrottleOk.snoc_nonReceive prior (hne_recv e member))
    · refine ⟨TcpLayerTopTimersUserTimeout.property_append_of_snoc (P := fun q => IsnClockDrivenOkWith handedOff cookie net (cfgOf secret) a q reopened) hIsn.1
        (fun _ e member prior => IsnClockDrivenOkWith.snoc_nonSend prior (hne_sent e member)), ?_⟩
      cases kind with
      | orphanExpired => exact hIsn.2.append_expiry hcond
      | _ => exact hIsn.2.append (by simp [es, timerCloseEntries, orphanCloseEntries])
  -- Part 2: NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x m hi hact
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
      rw [List.getElem?_append_left hilt] at hi
      have := hNoReset i x m hi hact; have := hlen_le; omega
    · intro i ti cl hi hfin
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        have := hNoClosed i ti cl hi hfin; have := hlen_le; omega
      · cases kind with
        | idleUserTimeout | idleKeepAlive | r2Timeout | r2ToListen | orphanExpired =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          exact (noNormalClose (by intro impossible; cases impossible) (List.mem_of_getElem? hi) hfin).elim
        | timeWaitDone =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
              | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
          simp only [tr', es, timerCloseEntries, List.length_append, List.length_cons, List.length_nil]
          omega
    · intro i x m hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_eq hilt], by rwa [List.getElem?_append_left hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_icmp w hw ti ie)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hinf hron
      have := hNoIcmp i ti ie hi hsoft hinf hron; have := hlen_le; omega
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_user w hw ti .close)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      have := hlen_le
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at heo hr2 hreach hpa
        have := hNoR2 i ti hi y heo r2 hr2 hreach hpa; have := hlen_le; omega
      · cases kind with
        | timeWaitDone | idleUserTimeout | idleKeepAlive | orphanExpired =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hm := List.mem_of_getElem? hi
          simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h <;> cases h
        | r2Timeout =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
              | succ d' =>
                cases d' with
                | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
          simp only [tr', es, timerCloseEntries, List.length_append, List.length_cons, List.length_nil]
          omega
        | r2ToListen =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
              | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
          simp only [tr', es, timerCloseEntries, List.length_append, List.length_cons, List.length_nil]
          omega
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
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hexp
        have := hNoUtExp i ti hi hexp; have := hlen_le; omega
      · cases kind with
        | timeWaitDone | idleUserTimeout | idleKeepAlive | orphanExpired =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hm := List.mem_of_getElem? hi
          simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h <;> cases h
        | r2Timeout =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
              | succ d' =>
                cases d' with
                | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
          have hieq : i = tr.length := by omega
          subst hieq
          simp only [es, timerCloseEntries, Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq, Entry.timerExpired.injEq] at hi
          subst hi
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hcond.1] at hexp
          cases hexp
        | r2ToListen =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
              | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
          have hieq : i = tr.length := by omega
          subst hieq
          simp only [es, timerCloseEntries, Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq, Entry.timerExpired.injEq] at hi
          subst hi
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hcond.1.1] at hexp
          cases hexp
    · intro i ti hi hexp
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [List.getElem?_append_left hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_append_of_lt tr es hklt])
        · exact Or.inr ⟨j, te, hji, by rwa [List.getElem?_append_left (by omega)],
            by rwa [inResponse_append_of_lt tr es hilt], by rwa [inResponse_append_of_lt tr es hklt]⟩
      · cases kind with
        | timeWaitDone | orphanExpired =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hm := List.mem_of_getElem? hi
          simp only [es, timerCloseEntries, orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h <;> cases h
        | idleUserTimeout =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
              | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
          have hieq : i = tr.length := by omega
          subst hieq
          refine ⟨tr.length + 1, t, ?_, Or.inl (inResponse_append_next tr _ _ [])⟩
          rw [List.getElem?_append_right (by omega)]; simp [es, timerCloseEntries, orphanCloseEntries]
        | idleKeepAlive =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
              | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
          have hieq : i = tr.length := by omega
          subst hieq
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hexp
          rw [TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_false_of_none_outstanding a tr ti hcond.1] at hexp
          cases hexp
        | r2Timeout =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub1 : i - tr.length = 1 := by
            cases h : i - tr.length with
            | zero => rw [h] at hi; simp [es, timerCloseEntries, orphanCloseEntries] at hi
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => rfl
              | succ d' =>
                cases d' with
                | zero => simp [es, timerCloseEntries, orphanCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
          have hieq : i = tr.length + 1 := by omega
          subst hieq
          rw [hsub1] at hi
          simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
          obtain ⟨rfl, _⟩ := hi
          rw [timerClose_proj_take_r2] at hexp
          rw [userTimeoutExpiredAt_snoc_nonTxRx a tr (.timerExpired t) t
            ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
             (fun _ h => by cases h), (fun _ h => by cases h)⟩
            (fun _ _ h => by cases h), hcond.1] at hexp
          cases hexp
        | r2ToListen =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub1 : i - tr.length = 1 := by
            cases h : i - tr.length with
            | zero => rw [h] at hi; simp [es, timerCloseEntries, orphanCloseEntries] at hi
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => rfl
              | succ _ => simp [es, timerCloseEntries, orphanCloseEntries] at hi
          have hieq : i = tr.length + 1 := by omega
          subst hieq
          rw [hsub1] at hi
          simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
          obtain ⟨rfl, _⟩ := hi
          rw [timerClose_proj_take_r2ToListen] at hexp
          rw [userTimeoutExpiredAt_snoc_nonTxRx a tr (.timerExpired t) t
            ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
             (fun _ h => by cases h), (fun _ h => by cases h)⟩
            (fun _ _ h => by cases h), hcond.1.1] at hexp
          cases hexp


end TcpLayerTopTimersCloseRfc
