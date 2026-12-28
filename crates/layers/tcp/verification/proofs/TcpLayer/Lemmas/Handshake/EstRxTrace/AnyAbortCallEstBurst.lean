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
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst.Tail

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeTickTrace
open TcpLayerTopHandshakePreEstRxTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeEstRxTrace

/-! ## Core `SYN-SENT` / `SYN-RECEIVED` → `ESTABLISHED` trace preservation theorem -/

theorem endpointTraceUntimed_and_noPending_est_rx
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
    (hnab : tr.any Entry.abortCall = false)
    (hno_loss : ∀ e ∈ tr, ∀ ti y, e ≠ Entry.lossDetected ti y)
    (hact : x.d.action = .process)
    (hact_open : (peerSyn (proj tr)).isNone = true → x.seg.isSyn = true →
      x.d.activeOpen = openedActively tr ∧ x.d.reopen = (reopened && tr.all Entry.setting))
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x)
    (hloc : m.localAddress = net.localAddress)
    (hrr : x.arrival.returnRoute = none)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.received x]))
    (hcg_iw : cg.cwnd ≤ initialWindow cg.smss)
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
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ estBurst M x m rtt cg urg) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a (tr ++ estBurst M x m rtt cg urg) reopened (cookie := cookie) := by
  let suf := estBurst M x m rtt cg urg
  let tr' := tr ++ suf
  have hsuf_eq : suf = .received x m :: estTail M x.t rtt cg urg := estBurst_eq_cons M x m rtt cg urg
  have hnr0 : (Entry.received x m : Entry M).isReaction = false := rfl
  have hmisc := estBurst_not_mem_misc (M := M) x m rtt cg urg
  have hmisc_probe : ∀ ti, Entry.probeExpired ti ∉ suf := fun ti => by
    cases rtt <;> cases urg <;> simp [suf, estBurst]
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
  obtain ⟨hTail, hNo'⟩ := endpointTraceUntimed_and_noPending_est_rx_tail
    cfgOf secret net tolPpm cfg a tr reopened x m rtt cg urg htr hno ht hnest hntw hest'
    hphase_ns hnab hno_loss hact hact_open hchallenge hloc hrr hvalid' hcg_iw hcg_sl hcg_smss
    hrtt_some hrtt_none hurg_some hurg_none
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, ⟨hRetxTim, hExpiry⟩, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, hIcmp, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hThrottle, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2, hNoProbe,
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
  refine ⟨?_, hNo'⟩
  · refine ⟨?_, ?_, hCfgV, hTsEq, by rw [hproj']; exact hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hTail⟩
    -- ShapeOk
    · intro e he
      rw [List.mem_append] at he
      rcases he with h | h
      · exact hShape e h
      · exact estBurst_forall_mem (P := fun z => match z with
          | .wire (.sent _) => False | .wire (.received _) => False | _ => True)
          trivial (fun _ _ => trivial) trivial (fun _ _ => trivial) e h
    -- EntryTimesOk
    · intro i j hij e1 e2 he1 he2
      by_cases hjlt : j < tr.length
      · rw [getElem?_append_lt (by omega)] at he1
        rw [getElem?_append_lt hjlt] at he2
        exact hTimes i j hij e1 e2 he1 he2
      · rw [List.getElem?_append_right (by omega)] at he2
        rw [estBurst_mem_time (List.mem_of_getElem? he2)]
        by_cases hilt : i < tr.length
        · rw [getElem?_append_lt hilt] at he1
          exact ht e1 (List.mem_of_getElem? he1)
        · rw [List.getElem?_append_right (by omega)] at he1
          rw [estBurst_mem_time (List.mem_of_getElem? he1)]
    -- RttClearOk
    · exact htriv_suf hRttClear (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- RetransmitTimingOk
    · exact ⟨htriv_suf hRetxTim (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial),
        htriv_suf hExpiry (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)⟩
    -- TimeoutResendOk
    · intro i j t0 hij hi hne
      dsimp only
      intro s ms hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hne hsack
      rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hlt
      rw [take_append_le tr suf (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_append_lt (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne s ms hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_append_lt (by omega)],
        by rwa [take_append_le tr suf (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      by_cases hklt : k < tr.length
      · rw [getElem?_append_lt hklt] at hk
        obtain ⟨j, x0, m0, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
        refine ⟨j, x0, m0, hjk, by rwa [take_append_le tr suf (by omega)],
          by rwa [take_append_le tr suf (by omega)],
          by rwa [take_append_le tr suf (by omega)], ?_⟩
        rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
        · left
          exact ⟨i, s, n, hij, by rwa [getElem?_append_lt (by omega)],
            by rwa [take_append_le tr suf (by omega)],
            by rwa [take_append_le tr suf (by omega)], hr,
            by rwa [take_append_le tr suf (by omega)]⟩
        · right
          exact ⟨by rwa [take_append_le tr suf (by omega)], hticks⟩
      · rw [List.getElem?_append_right (by omega)] at hk
        cases hrtt_eq : rtt with
        | none =>
          have hm := List.mem_of_getElem? hk
          cases urg <;> simp [suf, estBurst, hrtt_eq] at hm
        | some r0 =>
          have hidx : k = tr.length + 1 := by
            cases urg with
            | none =>
              have hlen := (List.getElem?_eq_some_iff.mp hk).1
              simp only [suf, estBurst, hrtt_eq, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
              by_cases h0 : k - tr.length = 0
              · rw [h0] at hk; simp [suf, estBurst, hrtt_eq] at hk
              · by_cases h1 : k - tr.length = 1
                · omega
                · have h2 : k - tr.length = 2 := by omega
                  rw [h2] at hk; simp [suf, estBurst, hrtt_eq] at hk
            | some n =>
              have hlen := (List.getElem?_eq_some_iff.mp hk).1
              simp only [suf, estBurst, hrtt_eq, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
              by_cases h0 : k - tr.length = 0
              · rw [h0] at hk; simp [suf, estBurst, hrtt_eq] at hk
              · by_cases h1 : k - tr.length = 1
                · omega
                · by_cases h2 : k - tr.length = 2
                  · rw [h2] at hk; simp [suf, estBurst, hrtt_eq] at hk
                  · have h3 : k - tr.length = 3 := by omega
                    rw [h3] at hk; simp [suf, estBurst, hrtt_eq] at hk
          subst hidx
          rw [show tr.length + 1 - tr.length = 1 by omega] at hk
          simp only [suf, estBurst, hrtt_eq, List.cons_append, List.nil_append,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Entry.rtt.injEq] at hk
          obtain ⟨-, rfl⟩ := hk
          obtain ⟨hacks, hdisj⟩ := hrtt_some r0 hrtt_eq
          have htk_tr_r : (tr ++ estBurst M x m (some r0) cg urg).take tr.length = tr := by
            rw [take_append_le tr _ (Nat.le_refl _), List.take_length]
          have htk_tr1_r : (tr ++ estBurst M x m (some r0) cg urg).take (tr.length + 1) = tr ++ [.received x m] := by
            rw [estBurst_eq_cons, List.take_append, List.take_of_length_le (by omega)]; simp
          refine ⟨tr.length, x, m, Nat.lt_succ_self _, ?_, ?_, ?_, ?_⟩
          · rw [htk_tr1_r]
            have hgl : (tr ++ [Entry.received x m]).getLast? = some (.received x m) := by simp
            have hlt := lastTrigger_of_getLast hgl rfl
            simpa using hlt
          · rw [htk_tr1_r]; simp
          · rw [htk_tr_r]; exact hacks
          · rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
            · left
              exact ⟨i, s, n, hij, by rwa [getElem?_append_lt hij],
                by rwa [take_append_le tr _ (by omega)], by rw [htk_tr_r]; exact hout, hr,
                by rw [htk_tr_r]; exact honce⟩
            · right
              exact ⟨by rw [htk_tr_r]; exact hts, hticks⟩
    -- RttPerRttOk
    · intro i j s n x0 m0 hij _ hi hj hck hss honce hout hsampling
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
    -- R1Ok
    · have keep : ∀ ys : List (Entry M), (∀ s n, Entry.sent s n ∉ ys) → R1Ok cfg a (tr ++ ys) := by
        intro ys
        induction ys using List.reverseRecOn with
        | nil => intro _; simpa using hR1
        | append_singleton ys e ih =>
          intro noSend
          rw [← List.append_assoc]
          exact r1Ok_snoc_nonSend cfg a _ e (fun s n h => noSend s n (by simp [h]))
            (ih fun s n h => noSend s n (by simp [h]))
      exact keep suf hmisc.1
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout hsa r2 hr2 => ?_,
        fun i ti hi _ y heo r2 hr2 hreach hpa => ?_, ?_,
        fun j z n hj hwp r2 hr2 => ?_, fun i ti hi _ r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 z n)
        rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hss hout hsa hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout hsa r2 hr2
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2.1 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hk⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], Or.inl (by rwa [getElem?_append_lt hklt])⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)],
            Or.inr ⟨by rwa [take_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt hklt]⟩⟩
      · exact htriv_suf hR2.2.2.1 (fun _ => trivial) (fun _ _ _ => trivial)
          (fun _ => trivial) (fun _ _ _ => trivial)
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 z n)
        rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hwp hr2 ⊢
        exact hR2.2.2.2.1 j z n hj hwp r2 hr2
      · have hilt := hi.expired.elim (lt_of_getElem?_append_not_mem · (hmisc.2.2.2.2.1 ti))
          (lt_of_getElem?_append_not_mem · (hmisc_probe ti))
        replace hi := (probeTimedOut_append hilt).mp hi
        rw [take_append_le tr suf (by omega)] at hr2 hpa
        rw [take_append_le tr suf (by omega)] at hreach
        have hi1 : i + 1 < tr.length := hNoProbe i ti hi r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2.2.2.2 i ti hi hi1 r2 hr2 hreach hpa
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)],
          by rwa [getElem?_append_lt hklt]⟩
    -- TimeoutCloseOk
    · intro i ti c hc hi
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2 ti c)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)]
      rcases hTimClose i ti c hc hi with
        ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ |
          ⟨hct, j, te, r2, hir, hj, hww, hwa, hr2, hreach⟩ | h2 | hW | h3
      · have hjlt : j < i := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_append_le tr suf (by omega)],
          by rwa [getElem?_append_lt (by omega)], ?_⟩
        rw [take_append_le tr suf (by omega)]
        exact ⟨hpa, heo, hr2, hreach, hsyn⟩
      · have hjlt : j < i := lt_of_inResponse hir
        refine Or.inr (Or.inl ⟨hct, j, te, r2, by rwa [inResponse_append_le tr suf (by omega)],
          (probeTimedOut_append (by omega)).mpr hj, ?_⟩)
        rw [take_append_le tr suf (by omega)]
        exact ⟨hww, hwa, hr2, hreach⟩
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hW)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
    -- KeepAliveOk
    · exact htriv_suf hKeepAlive (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- CongestionRecordsOk
    · let pre := (tr ++ [Entry.received x m]) ++
          (match rtt with | none => [] | some r => [.rtt x.t r])
      have hpre : CongestionRecordsOk (cfgOf secret) cfg.rto net a pre := by
        have received := hCongRec.snoc_nonSend_nonRecord (e := Entry.received x m)
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
        cases rtt with
        | none => simpa [pre] using received
        | some r =>
          simpa only [pre] using received.snoc_nonSend_nonRecord (e := Entry.rtt x.t r)
            (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      have hpre_take : tr'.take (tr.length + (match rtt with | none => 1 | some _ => 2)) = pre := by
        dsimp only [tr', suf, pre, estBurst]
        rw [List.take_append, List.take_of_length_le (by omega)]
        cases rtt <;> cases urg <;> simp [List.append_assoc]
      have hpre_none : congestionNow pre = none := by
        rw [← hpre_take]
        exact hcong_before_cg _ (Nat.le_refl _)
      have hpre_proj : proj pre = proj tr ++ [.received x] := by
        cases rtt <;> simp [pre, proj, List.filterMap_append, Entry.event?]
      have record : CongestionRecordOk (cfgOf secret) net a pre cg := by
        refine ⟨?_, hcg_smss, fun _ old => ?_⟩
        · simp only [CongestionStepOk, hpre_none, hpre_proj]
          exact ⟨hest', hcg_iw, hcg_sl⟩
        · rw [hpre_none] at old
          cases old
      have withRecord := hpre.snoc_nonSend (e := Entry.congestion x.t cg)
        (fun _ _ h => nomatch h) (fun _ _ h => by cases h; exact record)
      cases urg with
      | none =>
        cases rtt <;> simpa [tr', suf, estBurst, pre, List.append_assoc] using withRecord
      | some n =>
        cases rtt <;> simpa [tr', suf, estBurst, pre, List.append_assoc] using
          withRecord.snoc_nonSend_nonRecord (e := Entry.report x.t (.urgent n))
            (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    -- CaPerRttOk
    · intro i j s n x0 m0 hij hi hj hss hout
      rcases hrx_idx j x0 m0 hj with hjlt | ⟨hj_eq, hx_eq, hm_eq⟩
      · have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hss
        rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
        have hre_j := hre_eq j hjlt
        have hre_le := reactionEnd_le_length tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        dsimp only
        rw [hre_j, maxSmssInRange_append_lt tr suf hhi_lt, List.length_append]
        rw [range_filter_append_false (fun k hk1 _ => by simp; omega)]
        refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x0 m0 hij hi hj hss hout)
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_append_lt hklt, take_append_le tr suf (by omega)]
      · subst hj_eq; subst x0; subst m0
        dsimp only
        have hsum0 : (((List.range tr'.length).filter (fun k => i < k ∧ k ≤ reactionEnd tr' tr.length - 1)).map
            fun k => match tr'[k]?, congestionNow (tr'.take k) with
              | some (.congestion _ c), some pc =>
                if cubicOn (tr'.take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a (tr'.take k) = true then
                  c.cwnd - pc.cwnd
                else 0
              | _, _ => 0).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro v hv
          rw [List.mem_map] at hv
          obtain ⟨k, -, rfl⟩ := hv
          cases hk : tr'[k]? with
          | none => rfl
          | some e =>
            cases e with
            | congestion tk cv =>
              obtain ⟨hk_eq, -, -⟩ := hcg_idx k tk cv hk
              rw [hcong_before_cg k (by omega)]
            | _ => rfl
        exact le_trans (le_of_eq hsum0) (Nat.zero_le _)
    -- CwndBoundOk
    · exact htriv_suf hCwndBnd (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- EceTimerOk
    · refine ⟨fun i x0 m0 hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x0 m0 hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hmay hred hcv
        rw [take_append_le tr suf (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x0 m0 hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)],
          by rwa [hrto_re_eq i hilt]⟩
      · have hilt : i ≤ tr.length := by
          rcases hrx_idx i x0 m0 hi with before | ⟨atHead, _, _⟩ <;> omega
        rw [take_append_le tr suf hilt, hno_cong i] at hcv
        cases hcv
    -- EcnResponseOk
    · intro i x0 m0 pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hest hmay hcv hred
      rw [take_append_le tr suf (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x0 m0 pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append_lt (by omega)],
        by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect hflight j s ms hij hj hnsyn hnd hnp => ?_,
        fun i x0 m0 pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hcv hrec hect
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hest hect hflight
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight j s ms hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hest hmay hect hcv hred
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x0 m0 pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.1 ti)
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_append_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x0, m0, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_append_lt (by omega)],
            by rwa [take_append_le tr suf (by omega)], hlt, by rwa [take_append_le tr suf (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_append_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_append_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x0, m0, by rwa [getElem?_append_lt (by omega)], h1, h2,
            by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun x0 m0 hi hact0 => ?_, fun ti cl hi hfin => ?_⟩
      · rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
        · rw [getElem?_append_lt hilt] at hi
          have hi1 : i + 1 < tr.length := hNoReset i x0 m0 hi hact0
          obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x0 m0 hi hact0
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rw [getElem?_append_lt hklt, take_append_le tr suf (by omega)]; exact hk⟩
        · rw [hact] at hact0; cases hact0
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2 ti cl)
        rw [getElem?_append_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
    -- UrgentReportOk
    · intro i x0 m0 hi _ hact0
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
    -- SendUrgentOk
    · exact htriv_suf hSendUrg (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- WindowUpdateBackedOk
    · intro i s ms hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.1 s ms)
      have hjlt : j < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hba hwu hall ⊢
      rw [take_append_le tr suf (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_append_lt (by omega)])
      exact hWinUpd i s ms hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    -- UserCallsStateOk
    · exact htriv_suf hUserState (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j s ms hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 ti ci)
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j s ms hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun s ms hsm => ?_, fun x0 m0 hxm => ?_⟩
          · rw [List.mem_append] at hsm
            rcases hsm with h | h
            · exact hs s ms h
            · exact absurd h (hmisc.1 s ms)
          · rw [List.mem_append] at hxm
            rcases hxm with h | h
            · exact hr x0 m0 h
            · exact estBurst_forall_mem (P := fun e => ∀ x1 m1, e = .received x1 m1 → m1.localAddress = l)
                (fun x1 m1 heq => by obtain ⟨-, rfl⟩ := Entry.received.inj heq; exact hloc.trans hla)
                (fun _ _ _ _ heq => by cases heq)
                (fun _ _ heq => by cases heq)
                (fun _ _ _ _ heq => by cases heq) _ h x0 m0 rfl
        · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
          rw [getElem?_append_lt hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_append_lt (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j s ms hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_append_lt (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_append_lt hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j s ms hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_append_lt (by omega)]⟩
    -- PushOk
    · intro hnf
      exact htriv_suf (hPush hnf) (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- IcmpOk
    · obtain ⟨hIcmp, hMtu⟩ := hIcmp
      constructor
      · refine ⟨fun i ti ci hi => ?_, fun i ti ie' hi _ => ?_⟩
        · have hilt : i < tr.length := lt_of_getElem?_append_not_mem hi (by
            cases rtt <;> cases urg <;> simp [suf, estBurst])
          rw [getElem?_append_lt hilt] at hi; exact hIcmp.1 i ti ci hi
        · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.1 ti ie')
          rw [getElem?_append_lt hilt] at hi
          refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
          · rw [take_append_le tr suf (by omega)] at hinf hron
            have hi1 : i + 1 < tr.length := hNoIcmp i ti ie' hi hsoft hinf hron
            obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie' hi hi1).1 hsoft hinf hron
            exact ⟨t', by rwa [getElem?_append_lt hi1]⟩
          · refine ⟨fun s ms hk hrst => ?_, fun tk hk => ?_⟩
            · have hklt := lt_of_getElem?_append_not_mem hk (hmisc.1 s ms)
              have hi1 : i + 1 < tr.length := by omega
              rw [getElem?_append_lt hklt] at hk
              rw [take_append_le tr suf (by omega)]
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [getElem?_append_lt (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie' hi hi1).2 hsoft k hik hrep').1 s ms hk hrst
            · have hklt := lt_of_getElem?_append_not_mem hk (hmisc.2.2.2.2.2.2.2.2 tk .abort)
              have hi1 : i + 1 < tr.length := by omega
              rw [getElem?_append_lt hklt] at hk
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [getElem?_append_lt (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie' hi hi1).2 hsoft k hik hrep').2 tk hk
      · apply hMtu.append_neutral suf
        · intro i t e found
          exact hmisc.2.2.2.1 t e (List.mem_of_getElem? found)
        · intro i t n found
          have member := List.mem_of_getElem? found
          cases rtt <;> cases urg <;> simp [suf, estBurst] at member
    -- IpFieldsOk
    · exact htriv_suf hIpFields (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x0 m0 hi hrep _ => ?_, fun i x0 m0 hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x0 m0 hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hmin hlen7 => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
        rw [getElem?_append_lt hilt] at hi
        exact absurd rfl (hno_loss _ (List.mem_of_getElem? hi) ti y)
      · exact property_append_of_snoc (P := fun q => RecoveryRoundOk a q cfg.rto) hLossRec.2.1
          (fun _ e member prior => recoveryRoundOk_snoc_nonSend prior
            (fun sent info same => hmisc.1 sent info (same ▸ member)))
      · rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
        · rw [take_append_le tr suf (by omega)] at hrep
          unfold repairs at hrep; rw [hno_ep i] at hrep; cases hrep
        · rw [htk_tr, hrepairs_f] at hrep; cases hrep
      · rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
        · rw [take_append_le tr suf (by omega)] at hrep
          unfold repairs at hrep; rw [hno_ep i] at hrep; cases hrep
        · rw [htk_tr, hrepairs_f] at hrep; cases hrep
      · rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
        · rw [take_append_le tr suf (by omega)] at hrep
          unfold repairs at hrep; rw [hno_ep i] at hrep; cases hrep
        · rw [htk_tr, hrepairs_f] at hrep; cases hrep
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
        rw [getElem?_append_lt hilt] at hi
        exact absurd rfl (hno_loss _ (List.mem_of_getElem? hi) ti y)
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.1 s n)
        rw [take_append_le tr suf (by omega), hno_ep i] at hep; cases hep
    -- LocalAddressOk
    · intro i j s ms hij hj
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j s ms hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_append_lt hilt] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_append_lt hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro x0 m0 hx
      rw [List.mem_append] at hx
      rcases hx with h | h
      · exact hRetRoute x0 m0 h
      · exact estBurst_forall_mem (P := fun e => ∀ x1 m1, e = .received x1 m1 → x1.arrival.returnRoute.isSome →
            m1.ipOptions.any ipOptionUnderstood)
          (fun x1 m1 heq hrr1 => by obtain ⟨rfl, -⟩ := Entry.received.inj heq; simp [hrr] at hrr1)
          (fun _ _ _ _ heq => by cases heq)
          (fun _ _ heq => by cases heq)
          (fun _ _ _ _ heq => by cases heq) _ h x0 m0 rfl
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact htriv_suf hSendData (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    · exact htriv_suf hSendAfter (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    · exact htriv_suf hFinAfter (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    · apply forall_prefixes_append hAbortCall
      intro pe hpe hab
      have hne_rec : pe.2 = .received x m → False := fun h => by
        have hp0 : pe.1 = [] := by
          cases rtt <;> cases urg <;>
            simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append,
              prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
          · rcases hpe with rfl | rfl; rfl; cases h
          · rcases hpe with rfl | rfl | rfl; rfl; cases h; cases h
          · rcases hpe with rfl | rfl | rfl; rfl; cases h; cases h
          · rcases hpe with rfl | rfl | rfl | rfl; rfl; cases h; cases h; cases h
        rw [hp0, List.append_nil, hnab] at hab; cases hab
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
      exact estBurst_forall_mem (P := fun e => (e = .received x m → False) →
          match e with | .sent x _ => x.seg.header.flags.rst = true | .received _ _ => False | .wire (.closed _ c) => c = .abort | _ => True)
        (fun h => h rfl) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial) pe.2 hmem hne_rec
    · exact htriv_suf hRecvData (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)

end TcpLayerTopHandshakeEstRxTrace
