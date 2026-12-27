import TcpProtoSpec.SendStream
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Handshake.EstRxTrace.LossEpisodeNoneOfNoLossDetected
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst.Defs

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeTickTrace
open TcpLayerTopHandshakePreEstRxTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeEstRxTrace

theorem endpointTraceUntimed_and_noPending_est_rx_tail
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ e ∈ tr, e.time ≤ x.t)
    (hnest : established a (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hest' : established a (proj tr ++ [.received x]) = true)
    (hphase_ns : phase a (proj tr) ≠ .start)
    (_hnab : tr.any Entry.abortCall = false)
    (hno_loss : ∀ e ∈ tr, ∀ ti y, e ≠ Entry.lossDetected ti y)
    (hact : x.d.action = .process)
    (hact_open : (peerSyn (proj tr)).isNone = true → x.seg.isSyn = true →
      x.d.activeOpen = openedActively tr ∧ x.d.reopen = (reopened && tr.all Entry.setting))
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x)
    (hloc : m.localAddress = net.localAddress)
    (hrr : x.arrival.returnRoute = none)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.received x]))
    (_hcg_iw : cg.cwnd ≤ initialWindow cg.smss)
    (hcg_sl : synLost (proj tr ++ [.received x]) = true → cg.cwnd ≤ cg.smss)
    (hcg_smss : cg.smss ≤ smssCap (cfgOf secret) net a
      ((tr ++ [.received x m]) ++ (match rtt with | none => [] | some r => [.rtt x.t r])))
    (hrtt_some : ∀ r, rtt = some r →
      acksNew a (proj tr) x = true ∧
      ((∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧ streamSend a (proj (tr.take i)) s.seg = true ∧
          (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
            lt32 y (sndState a (proj tr ++ [.received x])).una = true) ∧
          r = x.t - s.t ∧ sentOnce a tr i s) ∨
       (tsOkNow a (proj tr ++ [.received x]) = true ∧
        ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧ r = ticks.toNat)))
    (hrtt_none : rtt = none →
      ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
        (cookie = false ∨ s.seg.header.flags.syn = false) →
        streamSend a (proj (tr.take i)) s.seg = true → sentOnce a tr i s →
        RttSamplingPossible a (tr ++ [.received x m]) i tr.length →
        ¬ (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
          lt32 y (sndState a (proj tr ++ [.received x])).una = true))
    (hurg_some : ∀ n, urg = some n →
      (peerFinSeq a (proj tr)).isNone = true ∧
      let consumed := (receivedStream tr).length
      ∃ uOff, rxUrgentOffset a (proj tr) x = some uOff ∧ consumed < uOff ∧
        (match rcvUpOffset a (proj tr) with
         | none => true
         | some v => decide (v ≤ consumed) || decide (v < uOff)) = true ∧
        n = uOff - consumed)
    (hurg_none : urg = none →
      (peerFinSeq a (proj tr)).isNone = true →
      let consumed := (receivedStream tr).length
      ∀ uOff, rxUrgentOffset a (proj tr) x = some uOff → consumed < uOff →
      (match rcvUpOffset a (proj tr) with
       | none => true
       | some v => decide (v ≤ consumed) || decide (v < uOff)) = false) :
    (AbortCloseOk net (cfgOf secret) a (tr ++ estBurst M x m rtt cg urg) (if (cfgOf secret).keepAliveAbortRst then some cfg else none) ∧
      RefusedOk net a (tr ++ estBurst M x m rtt cg urg) reopened ∧ CloseCallOk a (tr ++ estBurst M x m rtt cg urg) reopened ∧
      LossDetectedOk a (tr ++ estBurst M x m rtt cg urg) ∧ SynRequiresOpenOk a (tr ++ estBurst M x m rtt cg urg) reopened ∧
      UserTimeoutOk a (tr ++ estBurst M x m rtt cg urg) ∧ ReportSoundOk cfg a (tr ++ estBurst M x m rtt cg urg) ∧
      TimestampOfferOkWith staleOffer a (tr ++ estBurst M x m rtt cg urg) reopened ∧
      ChallengeThrottleOk (cfgOf secret) cfg a (tr ++ estBurst M x m rtt cg urg) ∧
      IsnClockDrivenOkWith handedOff cookie net (cfgOf secret) a (tr ++ estBurst M x m rtt cg urg) reopened ∧
      OrphanCloseOk cfg a (tr ++ estBurst M x m rtt cg urg)) ∧
    NoPendingEndpointObligations cfg a (tr ++ estBurst M x m rtt cg urg) reopened (cookie := cookie) := by
  let suf := estBurst M x m rtt cg urg
  let tr' := tr ++ suf
  have hsuf_eq : suf = .received x m :: estTail M x.t rtt cg urg := estBurst_eq_cons M x m rtt cg urg
  have hnr0 : (Entry.received x m : Entry M).isReaction = false := rfl
  have hmisc := estBurst_not_mem_misc (M := M) x m rtt cg urg
  have hproj' : proj tr' = proj tr ++ [.received x] := estBurst_proj tr x m rtt cg urg
  have hre_eq : ∀ j, j < tr.length → reactionEnd tr' j = reactionEnd tr j := fun j hj => by
    dsimp only [tr']; rw [hsuf_eq]
    exact reactionEnd_append_nonReaction tr (.received x m) _ hnr0 hj
  have hre_rx : reactionEnd tr' tr.length = tr'.length := reactionEnd_estBurst_at_rx tr x m rtt cg urg
  have hrto_re_eq : ∀ j, j < tr.length → rtoAtReaction cfg.rto a tr' j = rtoAtReaction cfg.rto a tr j := fun j hj => by
    dsimp only [tr']; rw [hsuf_eq]
    exact rtoAtReaction_append_nonReaction cfg.rto a tr (.received x m) _ hnr0 hj
  have htk_tr : tr'.take tr.length = tr := by
    rw [take_append_le tr suf (Nat.le_refl _), List.take_length]
  have htk_tr1 : tr'.take (tr.length + 1) = tr ++ [.received x m] := by
    dsimp only [tr']; rw [hsuf_eq]
    rw [List.take_append, List.take_of_length_le (by omega)]
    simp
  have hsamp_rx : ∀ i, RttSamplingPossible a tr' i tr.length →
      RttSamplingPossible a (tr ++ [.received x m]) i tr.length := fun i h => by
    have hsplit : tr' = (tr ++ [.received x m]) ++ estTail M x.t rtt cg urg := by
      dsimp only [tr']; rw [hsuf_eq]; simp
    rw [hsplit] at h
    exact (rttSamplingPossible_append a _ _ i tr.length (by simp)).mp h
  have hno_ep := lossEpisode_none_of_no_lossDetected (a := a) hno_loss
  have hrepairs_f : repairs a tr x = false := by
    unfold repairs
    have h0 := hno_ep tr.length
    rw [List.take_length] at h0
    rw [h0]
  have hrx_idx : ∀ i x0 m0, tr'[i]? = some (.received x0 m0) →
      i < tr.length ∨ (i = tr.length ∧ x0 = x ∧ m0 = m) := by
    intro i x0 m0 hi
    by_cases hilt : i < tr.length
    · exact Or.inl hilt
    · right
      rw [List.getElem?_append_right (by omega)] at hi
      have h0 : i - tr.length = 0 := by
        cases hr : i - tr.length with
        | zero => rfl
        | succ d =>
          rw [hr, hsuf_eq, List.getElem?_cons_succ] at hi
          have hmem := List.mem_of_getElem? hi
          have hre := estTail_all_reaction x.t rtt cg urg _ hmem
          cases hre
      have heq_i : i = tr.length := by omega
      subst heq_i
      rw [h0, hsuf_eq] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at hi
      exact ⟨rfl, hi.1.symm, hi.2.symm⟩
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, hIcmp, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hThrottle, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  have hno_cong := congestionNow_none_of_not_established hCongRec hnest
  have hcg_idx : ∀ k tk cv, tr'[k]? = some (.congestion tk cv) →
      k = tr.length + (match rtt with | none => 1 | some _ => 2) ∧ tk = x.t ∧ cv = cg := by
    intro k tk cv hk
    by_cases hklt : k < tr.length
    · exfalso
      rw [getElem?_append_lt hklt] at hk
      have h0 := hno_cong (k + 1)
      have hmem : Entry.congestion tk cv ∈ tr.take (k + 1) := by
        have hget : (tr.take (k + 1))[k]? = some (.congestion tk cv) := by
          rw [List.getElem?_take_of_lt (by omega)]; exact hk
        exact List.mem_of_getElem? hget
      exact congestionNow_ne_none_of_mem hmem h0
    · rw [List.getElem?_append_right (by omega)] at hk
      cases rtt with
      | none =>
        cases urg with
        | none =>
          have hlen := (List.getElem?_eq_some_iff.mp hk).1
          simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
          by_cases h0 : k - tr.length = 0
          · rw [h0] at hk; simp [suf, estBurst] at hk
          · have h1 : k - tr.length = 1 := by omega
            rw [h1] at hk; simp [suf, estBurst] at hk
            dsimp only
            exact ⟨by omega, hk.1.symm, hk.2.symm⟩
        | some n =>
          have hlen := (List.getElem?_eq_some_iff.mp hk).1
          simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
          by_cases h0 : k - tr.length = 0
          · rw [h0] at hk; simp [suf, estBurst] at hk
          · by_cases h1 : k - tr.length = 1
            · rw [h1] at hk; simp [suf, estBurst] at hk
              dsimp only
              exact ⟨by omega, hk.1.symm, hk.2.symm⟩
            · have h2 : k - tr.length = 2 := by omega
              rw [h2] at hk; simp [suf, estBurst] at hk
      | some r =>
        cases urg with
        | none =>
          have hlen := (List.getElem?_eq_some_iff.mp hk).1
          simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
          by_cases h0 : k - tr.length = 0
          · rw [h0] at hk; simp [suf, estBurst] at hk
          · by_cases h1 : k - tr.length = 1
            · rw [h1] at hk; simp [suf, estBurst] at hk
            · have h2 : k - tr.length = 2 := by omega
              rw [h2] at hk; simp [suf, estBurst] at hk
              dsimp only
              exact ⟨by omega, hk.1.symm, hk.2.symm⟩
        | some n =>
          have hlen := (List.getElem?_eq_some_iff.mp hk).1
          simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
          by_cases h0 : k - tr.length = 0
          · rw [h0] at hk; simp [suf, estBurst] at hk
          · by_cases h1 : k - tr.length = 1
            · rw [h1] at hk; simp [suf, estBurst] at hk
            · by_cases h2 : k - tr.length = 2
              · rw [h2] at hk; simp [suf, estBurst] at hk
                dsimp only
                exact ⟨by omega, hk.1.symm, hk.2.symm⟩
              · have h3 : k - tr.length = 3 := by omega
                rw [h3] at hk; simp [suf, estBurst] at hk
  have hcong_before_cg : ∀ k, k ≤ tr.length + (match rtt with | none => 1 | some _ => 2) →
      congestionNow (tr'.take k) = none := by
    intro k hk
    by_cases hle : k ≤ tr.length
    · rw [take_append_le tr suf hle]; exact hno_cong k
    · have htk_eq : tr'.take k = tr ++ suf.take (k - tr.length) := by
        dsimp only [tr']; rw [List.take_append, List.take_of_length_le (by omega)]
      rw [htk_eq]
      have hc0 : congestionNow tr = none := by have := hno_cong tr.length; rwa [List.take_length] at this
      have htake_no_cg : ∀ e ∈ suf.take (k - tr.length), ∀ t0 c0, e ≠ Entry.congestion t0 c0 := by
        intro e he t0 c0 heq; subst heq
        cases rtt with
        | none =>
          dsimp only at hk
          have h1 : k - tr.length = 1 := by omega
          rw [h1] at he; cases urg <;> simp [suf, estBurst] at he
        | some r =>
          dsimp only at hk
          have h12 : k - tr.length = 1 ∨ k - tr.length = 2 := by omega
          rcases h12 with h1 | h2
          · rw [h1] at he; cases urg <;> simp [suf, estBurst] at he
          · rw [h2] at he; cases urg <;> simp [suf, estBurst] at he
      unfold congestionNow at hc0 ⊢
      rw [List.reverse_append, List.filterMap_append]
      rw [List.filterMap_eq_nil_iff.mpr (fun e he => by
        have hm := List.mem_reverse.mp he
        cases e with
        | congestion t0 c0 => exact absurd rfl (htake_no_cg _ hm t0 c0)
        | idleRestart t0 c0 =>
          exfalso
          have hm' := List.mem_of_mem_take hm
          cases rtt <;> cases urg <;> simp [suf, estBurst] at hm'
        | _ => rfl)]
      simpa using hc0
  have htriv_suf : ∀ {P : List (Entry M) × Entry M → Prop},
      (∀ pe ∈ prefixes tr, P pe) →
      (∀ pre, P (pre, .received x m)) →
      (∀ pre r, rtt = some r → P (pre, .rtt x.t r)) →
      (∀ pre, P (pre, .congestion x.t cg)) →
      (∀ pre n, urg = some n → P (pre, .report x.t (.urgent n))) →
      ∀ pe ∈ prefixes (tr ++ suf), P pe := fun {P} hxs h1 h2 h3 h4 =>
    forall_prefixes_append hxs (fun pe hpe => by
      have hmem : pe.2 ∈ suf := by
        have : ∀ (pre xs : List (Entry M)) q, q ∈ prefixesAux pre xs → q.2 ∈ xs := by
          intro pre xs
          induction xs generalizing pre with
          | nil => intro q hq; cases hq
          | cons a rest ih =>
            intro q hq
            simp only [prefixesAux, List.mem_cons] at hq
            rcases hq with rfl | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih _ _ h)
        exact this [] suf pe hpe
      exact estBurst_forall_mem (P := fun e => P (tr ++ pe.1, e))
        (h1 _) (fun r hr => h2 _ r hr) (h3 _) (fun n hn => h4 _ n hn) pe.2 hmem)
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- AbortCloseOk
    · intro i ti hi
      exfalso
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2 ti .abort)
      rw [getElem?_append_lt hilt] at hi
      have hne_tr : ended (proj tr) = false :=
        (hvalid'.2.2.2.2.2.2.2.2.2.2 (proj tr, .received x)
          (by rw [withPrefix_snoc, List.mem_append, List.mem_singleton]; exact Or.inr rfl)).2.1
      have hmem_cl : Event.closed ti .abort ∈ proj tr :=
        List.mem_filterMap.mpr ⟨.wire (.closed ti .abort), List.mem_of_getElem? hi, rfl⟩
      have hend_of_closed : ∀ (p : List Event), Event.closed ti .abort ∈ p → ended p = true := by
        intro p hm
        induction p using List.reverseRecOn with
        | nil => cases hm
        | append_singleton init e ih =>
          unfold ended; rw [withPrefix_snoc, List.any_append]
          rw [List.mem_append, List.mem_singleton] at hm
          rcases hm with h | rfl
          · have := ih h; unfold ended at this; simp [this]
          · simp
      rw [hend_of_closed (proj tr) hmem_cl] at hne_tr; cases hne_tr
    -- RefusedOk
    · exact htriv_suf hRefused (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2 ti .userClose)
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 ti .close)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
    -- LossDetectedOk
    · exact htriv_suf hLossDet (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- SynRequiresOpenOk
    · apply forall_prefixes_append hSynReq
      intro pe hpe
      have hne_rec : pe.2 = .received x m → pe.1 = [] := fun h => by
        cases rtt <;> cases urg <;>
          simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append,
            prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        · rcases hpe with rfl | rfl; rfl; cases h
        · rcases hpe with rfl | rfl | rfl; rfl; cases h; cases h
        · rcases hpe with rfl | rfl | rfl; rfl; cases h; cases h
        · rcases hpe with rfl | rfl | rfl | rfl; rfl; cases h; cases h; cases h
      have hmem : pe.2 ∈ suf := by
        have : ∀ (pre xs : List (Entry M)) q, q ∈ prefixesAux pre xs → q.2 ∈ xs := by
          intro pre xs
          induction xs generalizing pre with
          | nil => intro q hq; cases hq
          | cons a rest ih =>
            intro q hq
            simp only [prefixesAux, List.mem_cons] at hq
            rcases hq with rfl | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih _ _ h)
        exact this [] suf pe hpe
      exact estBurst_forall_mem (P := fun e => (e = .received x m → pe.1 = []) →
          match e with
          | .sent x1 _ => x1.seg.isInitialSyn = true → openedActively (tr ++ pe.1) = true
          | .received x1 _ =>
            (phase a (proj (tr ++ pe.1)) = .start → x1.d.action = .process →
              listening (tr ++ pe.1) = true ∨ (reopened = true ∧ (tr ++ pe.1).all Entry.setting = true) ∨
              activeOpening (tr ++ pe.1) = true) ∧
            ((peerSyn (proj (tr ++ pe.1))).isNone = true → x1.seg.isSyn = true → x1.d.action = .process →
              x1.d.activeOpen = openedActively (tr ++ pe.1) ∧
                x1.d.reopen = (reopened && (tr ++ pe.1).all Entry.setting))
          | _ => True)
        (fun h0 => ⟨fun hph _ => by rw [h0 rfl, List.append_nil] at hph; exact absurd hph hphase_ns,
          fun hps hsyn _ => by rw [h0 rfl, List.append_nil] at hps ⊢; exact hact_open hps hsyn⟩)
        (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial) pe.2 hmem hne_rec
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hexp
        have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt],
            fun j hij hjk s ms => by rw [getElem?_append_lt (by omega)]; exact hns j hij hjk s ms⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2 ti .timeout)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [getElem?_append_lt hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_append_le tr suf (by omega)])
        · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append_lt (by omega)],
            by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [inResponse_append_le tr suf (by omega)]⟩
    -- ReportSoundOk
    · intro i ti r hi
      by_cases hilt : i < tr.length
      · rw [getElem?_append_lt hilt] at hi
        have hrs := hRepSound i ti r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tc, cl, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], hfin⟩
        | aborted =>
          rcases hrs with ⟨j, x0, m0, hir, hj, hact0⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
            ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x0, m0, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], hact0⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩)
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩)))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩)))
        | refused =>
          obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], hact,
            by rwa [take_append_le tr suf (by omega)]⟩
        | closing =>
          obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tu, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)],
            by rwa [take_append_le tr suf (by omega)]⟩
        | urgent n =>
          obtain ⟨j, x0, m0, hji, hire, hj, hact0, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
          exact ⟨j, x0, m0, hji, by rwa [hre_eq j (by omega)],
            by rwa [getElem?_append_lt (by omega)], hact0,
            by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)],
            uOff, by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)],
            by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, t0, ie', hir, hj, h1, h2, h3, h4, h5⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, t0, ie', by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], h1, h2, h3, h4,
            by rwa [take_append_le tr suf (by omega)]⟩
        | excessiveRetransmission =>
          rw [take_append_le tr suf (by omega)]; exact hrs
        | userTimeout =>
          rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, te, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
        | abandoned n =>
          rcases hrs with ⟨j, x, m, hir, hj, hact, hposq, hleq⟩ |
              ⟨j, tc, c, hir, hj, hc, hposq, hleq⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x, m, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], hact,
              by rwa [take_append_le tr suf (by omega)],
              by rwa [take_append_le tr suf (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, c, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], hc,
              by rwa [take_append_le tr suf (by omega)],
              by rwa [take_append_le tr suf (by omega)]⟩
      · rw [List.getElem?_append_right (by omega)] at hi
        cases hurg_eq : urg with
        | none =>
          have hm := List.mem_of_getElem? hi
          cases rtt <;> simp [suf, estBurst, hurg_eq] at hm
        | some n0 =>
          have hidx : i = tr.length + (match rtt with | none => 2 | some _ => 3) := by
            cases rtt with
            | none =>
              have hlen := (List.getElem?_eq_some_iff.mp hi).1
              simp only [suf, estBurst, hurg_eq, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
              by_cases h0 : i - tr.length = 0
              · rw [h0] at hi; simp [suf, estBurst, hurg_eq] at hi
              · by_cases h1 : i - tr.length = 1
                · rw [h1] at hi; simp [suf, estBurst, hurg_eq] at hi
                · dsimp only; omega
            | some r0 =>
              have hlen := (List.getElem?_eq_some_iff.mp hi).1
              simp only [suf, estBurst, hurg_eq, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
              by_cases h0 : i - tr.length = 0
              · rw [h0] at hi; simp [suf, estBurst, hurg_eq] at hi
              · by_cases h1 : i - tr.length = 1
                · rw [h1] at hi; simp [suf, estBurst, hurg_eq] at hi
                · by_cases h2 : i - tr.length = 2
                  · rw [h2] at hi; simp [suf, estBurst, hurg_eq] at hi
                  · dsimp only; omega
          subst hidx
          have hr_eq : r = .urgent n0 := by
            cases rtt with
            | none =>
              rw [show tr.length + 2 - tr.length = 2 by omega] at hi
              simp only [suf, estBurst, hurg_eq, List.append_nil, List.cons_append, List.nil_append,
                List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Entry.report.injEq] at hi
              exact hi.2.symm
            | some r0 =>
              rw [show tr.length + 3 - tr.length = 3 by omega] at hi
              simp only [suf, estBurst, hurg_eq, List.append_nil, List.cons_append, List.nil_append,
                List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Entry.report.injEq] at hi
              exact hi.2.symm
          subst hr_eq
          obtain ⟨hfin, uOff, huo, hcu, hup, hn0⟩ := hurg_some n0 hurg_eq
          have htk_tr_u : (tr ++ estBurst M x m rtt cg (some n0)).take tr.length = tr := by
            rw [take_append_le tr _ (Nat.le_refl _), List.take_length]
          refine ⟨tr.length, x, m, by cases rtt <;> dsimp only <;> omega, ?_, ?_, hact, ?_, ?_, uOff, ?_, ?_, ?_, ?_⟩
          · rw [reactionEnd_estBurst_at_rx]; cases rtt <;> simp [estBurst]
          · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, estBurst_eq_cons]; rfl
          · rw [htk_tr_u]; exact phase_synchronized_of_established hest'
          · rw [htk_tr_u]; exact hfin
          · rw [htk_tr_u]; exact huo
          · rw [htk_tr_u]; exact hcu
          · rw [htk_tr_u]; exact hup
          · rw [htk_tr_u]; exact hn0
    · have receivedOffer : TimestampOfferOkWith staleOffer a (tr ++ [.received x m]) reopened :=
        timestampOfferOkWith_snoc (fun _ _ h => nomatch h)
          (fun _ _ _ h => by
            rcases h with htw | ⟨hph, _, _⟩
            · rw [hntw] at htw; cases htw
            · exact absurd hph hphase_ns) hTsOffer
      have receivedThrottle : ChallengeThrottleOk (cfgOf secret) cfg a (tr ++ [.received x m]) :=
        hThrottle.snoc (fun _ _ found => by cases found; exact hchallenge)
      have receivedIsn := hIsn.1.snoc_nonSend (e := Entry.received x m) (fun _ _ h => nomatch h)
      rw [estBurst_eq_cons, show tr ++ Entry.received x m :: estTail M x.t rtt cg urg =
        (tr ++ [.received x m]) ++ estTail M x.t rtt cg urg by simp]
      exact property_append_of_snoc (P := fun q => TimestampOfferOkWith staleOffer a q reopened ∧
          ChallengeThrottleOk (cfgOf secret) cfg a q ∧
          IsnClockDrivenOkWith handedOff cookie net (cfgOf secret) a q reopened ∧
          OrphanCloseOk cfg a q)
        ⟨receivedOffer, receivedThrottle, receivedIsn, hIsn.2.snoc (fun _ same => nomatch same)⟩ (fun _ e member prior => by
          have reaction := estTail_all_reaction x.t rtt cg urg e member
          have noSend : ∀ s n, e ≠ .sent s n := by intro s n h; subst e; cases reaction
          have noReceive : ∀ r n, e ≠ .received r n := by intro r n h; subst e; cases reaction
          exact ⟨timestampOfferOkWith_snoc (fun s n h => (noSend s n h).elim)
              (fun r n h => (noReceive r n h).elim) prior.1,
            prior.2.1.snoc_nonReceive noReceive, prior.2.2.1.snoc_nonSend noSend,
            prior.2.2.2.snoc (fun _ same => by subst e; cases reaction)⟩)
  -- NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. reset recv
    · intro i x0 m0 hi hact0
      rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
      · rw [getElem?_append_lt hilt] at hi
        have := hNoReset i x0 m0 hi hact0
        simp only [tr', List.length_append]; omega
      · rw [hact] at hact0; cases hact0
    -- 2. closed finished/timeWaitDone
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2 ti cl)
      rw [getElem?_append_lt hilt] at hi
      have := hNoClosed i ti cl hi hfin
      simp only [tr', List.length_append]; omega
    -- 3. urgent
    · intro i x0 m0 hi hact0
      dsimp only
      intro hest hfin uOff huo hcu hup
      rcases hrx_idx i x0 m0 hi with hilt | ⟨hi_eq, hx_eq, hm_eq⟩
      · rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hest hfin huo hcu hup ⊢
        obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x0 m0 hi hact0 hest hfin uOff huo hcu hup
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, n, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hn⟩
      · subst hi_eq; subst x0; subst m0
        rw [htk_tr] at hest hfin huo hcu hup ⊢
        cases hurg_eq : urg with
        | none =>
          have hf := hurg_none hurg_eq hfin uOff huo hcu
          have hbot := hf.symm.trans hup
          cases hbot
        | some n0 =>
          obtain ⟨-, uOff', huo', -, -, hn0⟩ := hurg_some n0 hurg_eq
          rw [huo] at huo'; obtain rfl := Option.some.inj huo'
          cases rtt with
          | none =>
            refine ⟨tr.length + 2, x.t, n0, by omega, ?_, ?_, hn0⟩
            · rw [reactionEnd_estBurst_at_rx]; simp [estBurst]
            · simp [estBurst, List.getElem?_append_right]
          | some r0 =>
            refine ⟨tr.length + 3, x.t, n0, by omega, ?_, ?_, hn0⟩
            · rw [reactionEnd_estBurst_at_rx]; simp [estBurst]
            · simp [estBurst, List.getElem?_append_right]
    -- 4. icmp
    · intro i ti ie' hi hsoft hinf hron
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.1 ti ie')
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hinf hron
      have := hNoIcmp i ti ie' hi hsoft hinf hron
      simp only [tr', List.length_append]; omega
    -- 5. user close
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 ti .close)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [tr', List.length_append]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    -- 6. R2 timerExpired
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      simp only [tr', List.length_append]; omega
    -- 7. lossDetected 1
    · intro i ti y hi _
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
      rw [getElem?_append_lt hilt] at hi
      exact absurd rfl (hno_loss _ (List.mem_of_getElem? hi) ti y)
    -- 8. repairs
    · intro i x0 m0 hi hrep
      rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
      · rw [take_append_le tr suf (by omega)] at hrep
        unfold repairs at hrep; rw [hno_ep i] at hrep; cases hrep
      · rw [htk_tr, hrepairs_f] at hrep; cases hrep
    -- 9. lossDetected 2
    · intro i ti y hi _
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
      rw [getElem?_append_lt hilt] at hi
      exact absurd rfl (hno_loss _ (List.mem_of_getElem? hi) ti y)
    -- 10. RTT per RTT
    · intro i j s n x0 m0 hij hi hj hck hss honce hout hsampling
      rcases hrx_idx j x0 m0 hj with hjlt | ⟨hj_eq, hx_eq, hm_eq⟩
      · have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hss
        rw [take_append_le tr suf (by omega)] at honce
        rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hout
        have hsamp := (rttSamplingPossible_append a tr suf i j hjlt).mp hsampling
        obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x0 m0 hij hi hj hck hss honce hout hsamp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, hik, by rwa [hre_eq j hjlt], tk, r, by rwa [getElem?_append_lt hklt]⟩
      · subst hj_eq; subst x0; subst m0
        cases hrtt_eq : rtt with
        | some r0 =>
          refine ⟨tr.length + 1, by omega, ?_, x.t, r0, ?_⟩
          · rw [reactionEnd_estBurst_at_rx]; cases urg <;> simp [estBurst]
          · cases urg <;> simp [estBurst, List.getElem?_append_right]
        | none =>
          exfalso
          rw [getElem?_append_lt hij] at hi
          rw [take_append_le tr _ (by omega)] at hss
          rw [htk_tr] at honce hout
          rw [htk_tr1, proj_snoc_rx] at hout
          exact hrtt_none hrtt_eq i s n hij hi hck hss honce (hsamp_rx i hsampling) hout
    -- 11. userTimeout timerExpired
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hexp
      have := hNoUtExp i ti hi hexp
      simp only [tr', List.length_append]; omega
    -- 12. userTimeout closed
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2 ti .timeout)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_append_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_append_le tr suf (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append_lt (by omega)],
          by rwa [inResponse_append_le tr suf (by omega)],
          by rwa [inResponse_append_le tr suf (by omega)]⟩

/-! ## `RowMatchesInc` trace-update equations for `estBurst` -/

end TcpLayerTopHandshakeEstRxTrace
