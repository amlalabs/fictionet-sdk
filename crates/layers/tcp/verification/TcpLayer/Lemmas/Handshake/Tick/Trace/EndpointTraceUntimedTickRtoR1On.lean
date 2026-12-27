import TcpProtoSpec.SendStream
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Handshake.Tick.Trace.EndpointTraceUntimedTickRtoR1On.Tail

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTickTrace


private theorem endpointTraceUntimed_and_noPending_tick {cookie : Bool}    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (kind : TickKind)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hnest : established a (proj tr) = false)
    (hnab : (kind = .userTimeoutClose ∨ kind = .r2Close) → tr.any Entry.abortCall = false)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ kind.suffix M t)))
    (hut_close : kind = .userTimeoutClose →
      probesAnswered a (proj tr) = false ∧
      ∃ ms y f, userTimeoutNow tr = some ms ∧ earliestRtoPosition a tr = some y ∧
        (relistens a (proj tr) = false ∨ 0 < retransmissionTimeouts a tr y) ∧
        ordinaryRtoStallSince a tr y = some f ∧ f + ms ≤ t)
    (hr2_close : kind = .r2Close →
      userTimeoutExpiredAt a tr t = false ∧
      relistens a (proj tr) = false ∧
      probesAnswered a (proj tr) = false ∧
      ∃ y r2, earliestOutstanding a (proj tr) = some y ∧
        (thresholds cfg a tr y).2 = some r2 ∧ r2ReachedAtTimeout a tr y t r2 = true ∧
        (awaitingSynAck a (proj tr) = true → ∀ f, ordinaryRtoStallSince a tr y = some f → f + 180000 ≤ t))
    (hrto_live : (kind = .rtoOnly ∨ kind = .rtoR1Off ∨ kind = .rtoR1On) →
      userTimeoutExpiredAt a tr t = false ∧
      (∀ y, earliestRtoPosition a tr = some y →
        ∀ r2, (thresholds cfg a tr y).2 = some r2 → r2ReachedAtTimeout a tr y t r2 = true →
        probesAnswered a (proj tr) = true))
    (hr1_on : kind = .rtoR1On →
      ∃ y, outstanding (sndState a (proj tr)) y = true ∧
        reached a (tr ++ [.timerExpired t]) y t (thresholds cfg a tr y).1 = true ∧
        probesAnswered a (proj tr) = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ kind.suffix M t) reopened (cookie := cookie) ∧
    NoPendingEndpointObligations cfg a (tr ++ kind.suffix M t) reopened (cookie := cookie) := by
  let suf := kind.suffix M t
  let tr' := tr ++ suf
  obtain ⟨e0, tail, hsuf_eq, hnr0⟩ := tickKind_suffix_head (M := M) t kind
  have hmisc := tickKind_not_mem_misc (M := M) t kind
  have htxs_eq : txs (proj tr') = txs (proj tr) := by
    dsimp only [tr', suf]; rw [tickKind_proj]
    cases kind <;> simp [txs_snoc_closed]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by
    dsimp only [tr', suf]; rw [tickKind_proj]
    cases kind <;> simp [rxs_snoc_closed]
  have hre_eq : ∀ j, j < tr.length → reactionEnd tr' j = reactionEnd tr j := fun j hj => by
    dsimp only [tr', suf]; rw [hsuf_eq]
    exact reactionEnd_append_nonReaction tr e0 tail hnr0 hj
  have hrto_re_eq : ∀ j, j < tr.length → rtoAtReaction cfg.rto a tr' j = rtoAtReaction cfg.rto a tr j := fun j hj => by
    dsimp only [tr', suf]; rw [hsuf_eq]
    exact rtoAtReaction_append_nonReaction cfg.rto a tr e0 tail hnr0 hj
  obtain ⟨hTail, hNo'⟩ := endpointTraceUntimed_and_noPending_tick_tail
    cfgOf secret net tolPpm cfg a tr reopened t kind htr hno ht hnest hnab hvalid'
    hut_close hr2_close hrto_live hr1_on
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
  have hno_cong := congestionNow_none_of_not_established hCongRec hnest
  have htriv_suf : ∀ {P : List (Entry M) × Entry M → Prop},
      (∀ pe ∈ prefixes tr, P pe) →
      (∀ pre, P (pre, .wire (.closed t .timeout))) →
      (∀ pre, P (pre, .report t .userTimeout)) →
      (∀ pre, P (pre, .timerExpired t)) →
      (∀ pre, P (pre, .report t .aborted)) →
      (∀ pre, P (pre, .negativeAdvice t)) →
      (∀ pre, P (pre, .report t .excessiveRetransmission)) →
      ∀ pe ∈ prefixes (tr ++ suf), P pe := fun {P} hxs h1 h2 h3 h4 h5 h6 =>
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
      exact tickKind_forall_mem (P := fun e => P (tr ++ pe.1, e))
        (h1 _) (h2 _) (h3 _) (h4 _) (h5 _) (h6 _) pe.2 hmem)
  refine ⟨?_, hNo'⟩
  · refine ⟨?_, ?_, hCfgV, hTsEq, hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hTail⟩
    -- ShapeOk
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with h | h
      · exact hShape x h
      · exact tickKind_forall_mem (P := fun e => match e with
          | .wire (.sent _) => False | .wire (.received _) => False | _ => True)
          trivial trivial trivial trivial trivial trivial x h
    -- EntryTimesOk
    · intro i j hij x y hx hy
      by_cases hjlt : j < tr.length
      · rw [getElem?_append_lt (by omega)] at hx
        rw [getElem?_append_lt hjlt] at hy
        exact hTimes i j hij x y hx hy
      · rw [List.getElem?_append_right (by omega)] at hy
        have hy_t : y.time = t := tickKind_mem_time (List.mem_of_getElem? hy)
        rw [hy_t]
        by_cases hilt : i < tr.length
        · rw [getElem?_append_lt hilt] at hx
          exact ht x (List.mem_of_getElem? hx)
        · rw [List.getElem?_append_right (by omega)] at hx
          rw [tickKind_mem_time (List.mem_of_getElem? hx)]
    -- RttClearOk
    · exact htriv_suf hRttClear
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- RetransmitTimingOk
    · exact htriv_suf hRetxTim
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- TimeoutResendOk
    · intro i j t0 hij hi hne
      dsimp only
      intro x m hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 x m)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hne hsack
      rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hlt
      rw [take_append_le tr suf (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_append_lt (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne x m hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_append_lt (by omega)],
        by rwa [take_append_le tr suf (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_append_not_mem hk (hmisc.2.2.2.2.2.2.2.1 tk r)
      rw [getElem?_append_lt hklt] at hk
      obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, x, m, hjk, by rwa [take_append_le tr suf (by omega)],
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
    -- RttPerRttOk
    · intro i j s n x m hij _ hi hj hck hss honce hout hsampling
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.2.1 x m)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hss
      rw [take_append_le tr suf (by omega)] at honce
      rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr suf i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hck hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [hre_eq j hjlt], tk, r, by rwa [getElem?_append_lt hklt]⟩
    -- R1Ok
    · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 z n)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hss1
      rw [take_append_le tr suf (by omega)] at hss2 hnsa hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
          streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
        fun k hik hkj w o hk hsw =>
          hmid k hik hkj w o (by rwa [getElem?_append_lt (by omega)])
            (by rwa [take_append_le tr suf (by omega)])
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_append_lt (by omega)]⟩, r1Report_of_take_eq (take_append_le tr suf (Nat.le_of_lt hjlt)).symm hrep⟩
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout hsa r2 hr2 => ?_, fun i ti hi hi1' y heo r2 hr2 hreach hpa => ?_, ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 z n)
        rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hss hout hsa hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout hsa r2 hr2
      · by_cases hilt : i < tr.length
        · rw [getElem?_append_lt hilt] at hi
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
        · rw [List.getElem?_append_right (by omega)] at hi
          cases kind with
          | userTimeoutClose =>
            have hm := List.mem_of_getElem? hi; simp [suf, TickKind.suffix] at hm
          | r2Close =>
            have hidx : i = tr.length := by
              have hlen := (List.getElem?_eq_some_iff.mp hi).1
              simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
              by_cases h0 : i - tr.length = 0
              · omega
              · by_cases h1 : i - tr.length = 1
                · rw [h1] at hi; simp [suf, TickKind.suffix] at hi
                · have h2 : i - tr.length = 2 := by omega
                  rw [h2] at hi; simp [suf, TickKind.suffix] at hi
            subst hidx
            exact ⟨tr.length + 1, t, inResponse_next tr' tr.length,
              Or.inl (by simp [tr', suf, TickKind.suffix, List.getElem?_append_right])⟩
          | rtoOnly | rtoR1Off | rtoR1On =>
            have hidx : i = tr.length := by
              have hlen := (List.getElem?_eq_some_iff.mp hi).1
              by_cases h0 : i - tr.length = 0
              · omega
              · by_cases h1 : i - tr.length = 1
                · rw [h1] at hi; simp [suf, TickKind.suffix] at hi
                · have h2 : i - tr.length = 2 := by
                    simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen; omega
                  rw [h2] at hi; simp [suf, TickKind.suffix] at hi
            subst hidx
            simp only [Nat.sub_self, suf, TickKind.suffix, List.getElem?_cons_zero, Option.some.injEq,
              Entry.timerExpired.injEq] at hi
            subst ti
            rw [take_append_le tr suf (Nat.le_refl _), List.take_length] at heo hr2 hreach hpa
            have hpa_t := (hrto_live (by simp)).2 y heo r2 hr2 hreach
            rw [hpa_t] at hpa; cases hpa
      · exact htriv_suf hR2.2.2 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
          (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- TimeoutCloseOk
    · intro i ti c hc hi
      by_cases hilt : i < tr.length
      · rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)]
        rcases hTimClose i ti c hc hi with
          ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
        · have hjlt : j < i := lt_of_inResponse hir
          left
          refine ⟨j, te, y, r2, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], ?_⟩
          rw [take_append_le tr suf (by omega)]
          exact ⟨hpa, heo, hr2, hreach, hsyn⟩
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      · rw [List.getElem?_append_right (by omega)] at hi
        cases kind with
        | userTimeoutClose =>
          have hidx : i = tr.length := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · omega
            · have h1 : i - tr.length = 1 := by omega
              rw [h1] at hi; simp [suf, TickKind.suffix] at hi
          subst hidx
          simp only [Nat.sub_self, suf, TickKind.suffix, List.getElem?_cons_zero, Option.some.injEq,
            Entry.wire.injEq, Event.closed.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          rw [take_append_le tr suf (Nat.le_refl _), List.take_length]
          exact Or.inr (Or.inl ⟨rfl, hut_close rfl⟩)
        | r2Close =>
          have hidx : i = tr.length + 1 := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · rw [h0] at hi; simp [suf, TickKind.suffix] at hi
            · by_cases h1 : i - tr.length = 1
              · omega
              · have h2 : i - tr.length = 2 := by omega
                rw [h2] at hi; simp [suf, TickKind.suffix] at hi
          subst hidx
          have hti : ti = t := by
            rw [show tr.length + 1 - tr.length = 1 by omega] at hi
            simp only [suf, TickKind.suffix, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
            exact hi.1.symm
          subst ti
          obtain ⟨-, -, hpa, y, r2, heo, hr2, hreach, hsyn⟩ := hr2_close rfl
          have hout := outstanding_of_earliestOutstanding heo
          have htk : tr'.take (tr.length + 1) = tr ++ [.timerExpired t] := by
            dsimp only [tr', suf, TickKind.suffix]
            rw [List.take_append, List.take_of_length_le (by omega)]
            simp
          left
          refine ⟨tr.length, t, y, r2, inResponse_next tr' tr.length,
            by simp [tr', suf, TickKind.suffix, List.getElem?_append_right], ?_⟩
          rw [htk]; dsimp only
          have timerNotLower : ∀ t' y' syn, (Entry.timerExpired (Message := M) t) ≠
              .lowerDeferred t' y' syn := fun _ _ _ h => by cases h
          have synClock := ordinaryRtoStallSince_snoc_none a tr (.timerExpired t) rfl
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) timerNotLower y hout
          rw [proj_snoc_none tr (.timerExpired t) rfl, earliestRtoPosition_snoc_timer,
            thresholds_snoc_none cfg a tr (.timerExpired t) rfl (fun _ _ h => by cases h)
              timerNotLower y,
            reached_snoc_timeout a tr y t r2 hout, synClock]
          exact ⟨hpa, by simp [earliestRtoPosition, heo], hr2, hreach, hsyn⟩
        | rtoOnly | rtoR1Off | rtoR1On =>
          have hm := List.mem_of_getElem? hi; simp [suf, TickKind.suffix] at hm
    -- KeepAliveOk
    · exact htriv_suf hKeepAlive
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- CongestionRecordsOk
    · refine ⟨htriv_suf hCongRec.1
          (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial),
        fun i ti hi hest hcs heo hprobe j x m hij hj hss hdata => ?_,
        fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
        fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 x m)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hest hcs heo hprobe
        rw [take_append_le tr suf (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
          hCongRec.2.1 i ti hi hest hcs heo hprobe j x m hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append_lt (by omega)], hcwnd,
          fun hnr => by
            rw [take_append_le tr suf (by omega)] at hnr ⊢
            exact hss2 hnr⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hacks hrec hlep hpc
        rw [take_append_le tr suf (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
          hCongRec.2.2.1 i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append_lt (by omega)], hle⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi
        rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hpc hss
        rw [take_append_le tr suf (by omega : i + 1 ≤ tr.length)] at hcap
        obtain ⟨k, tk, cv, hik, hkj, hk⟩ :=
          hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
    -- CaPerRttOk
    · intro i j s n x m hij hi hj hss hout
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.2.1 x m)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hss
      rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
      have hre_j := hre_eq j hjlt
      have hre_le := reactionEnd_le_length tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      dsimp only
      rw [hre_j, maxSmssInRange_append_lt tr suf hhi_lt]
      rw [List.length_append]
      rw [range_filter_append_false (fun k hk1 _ => by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x m hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_append_lt hklt, take_append_le tr suf (by omega)]
    -- CwndBoundOk
    · exact htriv_suf hCwndBnd
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- EceTimerOk
    · refine ⟨fun i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hmay hred hcv
        rw [take_append_le tr suf (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)],
          by rwa [hrto_re_eq i hilt]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
        rw [take_append_le tr suf (by omega), hno_cong i] at hcv
        cases hcv
    -- EcnResponseOk
    · intro i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hest hmay hcv hred
      rw [take_append_le tr suf (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append_lt (by omega)],
        by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp => ?_,
        fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 x m)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hcv hrec hect
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 x m)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hest hect hflight hprobe
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hest hmay hect hcv hred
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2.2.1 ti)
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_append_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_append_lt (by omega)],
            by rwa [take_append_le tr suf (by omega)], hlt, by rwa [take_append_le tr suf (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_append_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_append_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rwa [getElem?_append_lt (by omega)], h1, h2,
            by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
        rw [getElem?_append_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i x m hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rw [getElem?_append_lt hklt, take_append_le tr suf (by omega)]; exact hk⟩
      · have hne_to : cl ≠ .timeout := by rcases hfin with rfl | rfl | rfl <;> intro h <;> cases h
        have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2.2.2 ti cl hne_to)
        rw [getElem?_append_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
    -- UrgentReportOk
    · intro i x m hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hn⟩
    -- SendUrgentOk
    · exact htriv_suf hSendUrg
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- WindowUpdateBackedOk
    · intro i x m hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.1 x m)
      have hjlt : j < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hba hwu hall ⊢
      rw [take_append_le tr suf (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_append_lt (by omega)])
      exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    -- UserCallsStateOk
    · exact htriv_suf hUserState
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.1 ti ci)
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
          · rw [List.mem_append] at hx
            rcases hx with h | h
            · exact hs x m h
            · exact absurd h (hmisc.1 x m)
          · rw [List.mem_append] at hx
            rcases hx with h | h
            · exact hr x m h
            · exact absurd h (hmisc.2.1 x m)
        · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 x m)
          rw [getElem?_append_lt hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_append_lt (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_append_lt (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_append_lt hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 x m)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_append_lt (by omega)]⟩
    -- PushOk
    · intro hnf
      exact htriv_suf (hPush hnf)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- IcmpOk and IcmpPathMtuOk
    · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie' hi _ => ?_⟩, ?_⟩
      · have hilt : i < tr.length := lt_of_getElem?_append_not_mem hi (by
          cases kind <;> simp [suf, TickKind.suffix])
        rw [getElem?_append_lt hilt] at hi; exact hIcmp.1 i ti ci hi
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti ie')
        rw [getElem?_append_lt hilt] at hi
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [take_append_le tr suf (by omega)] at hinf hron
          have hi1 : i + 1 < tr.length := hNoIcmp i ti ie' hi hsoft hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie' hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [getElem?_append_lt hi1]⟩
        · refine ⟨fun x m hk hrst => ?_, fun tk hk => ?_⟩
          · have hklt := lt_of_getElem?_append_not_mem hk (hmisc.1 x m)
            have hi1 : i + 1 < tr.length := by omega
            rw [getElem?_append_lt hklt] at hk
            rw [take_append_le tr suf (by omega)]
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_append_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie' hi hi1).2 hsoft k hik hrep').1 x m hk hrst
          · have hklt := lt_of_getElem?_append_not_mem hk
              (hmisc.2.2.2.2.2.2.2.2.2.2 tk .abort (by intro h; cases h))
            have hi1 : i + 1 < tr.length := by omega
            rw [getElem?_append_lt hklt] at hk
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_append_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie' hi hi1).2 hsoft k hik hrep').2 tk hk
      · apply hIcmpPmtu.append_neutral suf
        · intro i ti error entry
          exact hmisc.2.2.2.2.1 ti error (List.mem_of_getElem? entry)
        · intro i ti lim entry
          have member := List.mem_of_getElem? entry
          cases kind <;> simp [suf, TickKind.suffix] at member
    -- IpFieldsOk
    · exact htriv_suf hIpFields
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hmin hlen7 => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hle⟩
      · exact TcpLayerTopHandshakeReclaim.property_append_of_snoc (P := fun q => RecoveryRoundOk a q cfg.rto) hLossRec.2.1
          (fun _ e member prior => recoveryRoundOk_snoc_nonSend prior ((fun x m eq => hmisc.1 x m (eq ▸ member))))
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hle⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
        have hklt := lt_of_getElem?_append_not_mem hk (hmisc.2.2.2.2.2.2.1 tk cv)
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hklt] at hk
        rw [take_append_le tr suf (by omega)] at hrep
        rw [take_append_le tr suf (by omega)] at hcub hpc
        rw [hre_eq i hilt] at hrek
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ j →
                 ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hjk e' hj
          have hm := hmid j hij hjk e' (by rwa [getElem?_append_lt (by omega)])
          cases e' with
          | lossDetected _ _ | timerExpired _ => exact hm
          | congestion _ c' =>
            intro hre pc' hpc'
            rw [← hre_eq i hilt] at hre
            exact hm hre pc' (by rwa [take_append_le tr suf (by omega)])
          | _ => trivial
        exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.2.1 x' m')
        have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
        have hi'lt : i' < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hi'lt] at hi'; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hrep
        rw [take_append_le tr suf (by omega)] at hss
        rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
        have hre_j := hre_eq j hjlt
        have hre_le := reactionEnd_le_length tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre_j] at hmid ⊢
        rw [maxSmssInRange_append_lt tr suf hhi_lt, List.length_append]
        rw [range_filter_append_false (fun k hk1 _ => by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have hm := hmid k hik hkh e' (by rwa [getElem?_append_lt (by omega)])
          cases e' with
          | lossDetected _ _ | timerExpired _ => exact hm
          | congestion _ c' =>
            intro hre pc' hpc'
            rw [← hre_eq i hilt] at hre
            exact hm hre pc' (by rwa [take_append_le tr suf (by omega)])
          | _ => trivial
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_append_lt hklt, take_append_le tr suf (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.1 s n)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hss hep hmin
        refine Nat.le_trans (Nat.le_of_eq (minRttWindowCount_append_noSend hilt ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin hlen7)
        intro w hw s0 n0 h0
        subst h0
        exact hmisc.1 s0 n0 hw
    -- LocalAddressOk
    · intro i j x m hij hj
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 x m)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_append_lt hilt] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_append_lt hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro x m hx
      rw [List.mem_append] at hx
      rcases hx with h | h
      · exact hRetRoute x m h
      · exact absurd h (hmisc.2.1 x m)
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact htriv_suf hSendData
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    · exact htriv_suf hSendAfter
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    · exact htriv_suf hFinAfter
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    · apply forall_prefixes_append hAbortCall
      intro pe hpe hab
      cases kind with
      | userTimeoutClose =>
        simp only [suf, TickKind.suffix, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl
        · rw [List.append_nil, hnab (Or.inl rfl)] at hab; cases hab
        · trivial
      | r2Close =>
        simp only [suf, TickKind.suffix, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl
        · trivial
        · rw [List.any_append, hnab (Or.inr rfl)] at hab; simp [Entry.abortCall] at hab
        · trivial
      | rtoOnly =>
        simp only [suf, TickKind.suffix, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl; trivial
      | rtoR1Off =>
        simp only [suf, TickKind.suffix, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl <;> trivial
      | rtoR1On =>
        simp only [suf, TickKind.suffix, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> trivial
    · exact htriv_suf hRecvData
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)


theorem endpointTraceUntimed_tick_userTimeoutClose {cookie : Bool}    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hnest : established a (proj tr) = false)
    (hnab : tr.any Entry.abortCall = false)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hnpab : pendingAbort a (proj tr) = false)
    (hnla : lastAck a (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hpa : probesAnswered a (proj tr) = false)
    (ms : Nat) (y : UInt32) (f : Nat)
    (hms : userTimeoutNow tr = some ms)
    (heo : earliestRtoPosition a tr = some y)
    (hho : relistens a (proj tr) = false ∨ 0 < retransmissionTimeouts a tr y)
    (hst : ordinaryRtoStallSince a tr y = some f)
    (hle : f + ms ≤ t) :
    let tr' : List (Entry M) := tr ++ [.wire (.closed t .timeout), .report t .userTimeout]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr' reopened (cookie := cookie) ∧
    NoPendingEndpointObligations cfg a tr' reopened (cookie := cookie) ∧
    ended (proj tr') = true ∧
    owedReplies a (proj tr') = [] ∧
    pendingAbort a (proj tr') = false ∧
    RetransmittedOnExpiry a tr' ∧
    ActiveOpenSentOk net a tr' := by
  have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ TickKind.userTimeoutClose.suffix M t)) := by
    rw [tickKind_proj]
    exact validTraceUntimed_snoc_closed_timeout cfgOf secret net tolPpm a (proj tr) t
      htr.2.2.2.2.1 (entry_time_le_of_proj ht) hne hnrst hnpab hnla hntw
  have hpair := endpointTraceUntimed_and_noPending_tick cfgOf secret net tolPpm cfg a tr reopened t
    .userTimeoutClose htr hno ht hnest (fun _ => hnab) hvalid'
    (fun _ => ⟨hpa, ms, y, f, hms, heo, hho, hst, hle⟩)
    (fun h => by cases h) (fun h => by rcases h with h | h | h <;> cases h) (fun h => by cases h)
  have hproj : proj (tr ++ [.wire (.closed t .timeout), .report t .userTimeout]) =
      proj tr ++ [.closed t .timeout] := tickKind_proj tr t .userTimeoutClose
  have hend : ended (proj (tr ++ [.wire (.closed t .timeout), .report t .userTimeout])) = true := by
    rw [hproj]; exact ended_snoc_closed _ _ _
  have howed : owedReplies a (proj (tr ++ [.wire (.closed t .timeout), .report t .userTimeout])) = [] := by
    rw [hproj]; exact owedReplies_snoc_closed _ _ _ _
  have hpab : pendingAbort a (proj (tr ++ [.wire (.closed t .timeout), .report t .userTimeout])) = false := by
    rw [hproj]; exact pendingAbort_snoc_closed _ _ _ _
  exact ⟨hpair.1, hpair.2, hend, howed, hpab,
    fun _ _ _ _ _ => Or.inr (Or.inr hend),
    fun _ _ _ _ _ _ _ => Or.inr hend⟩

theorem endpointTraceUntimed_tick_r2Close {cookie : Bool}    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hnest : established a (proj tr) = false)
    (hnab : tr.any Entry.abortCall = false)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hnpab : pendingAbort a (proj tr) = false)
    (hnla : lastAck a (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hutf : userTimeoutExpiredAt a tr t = false)
    (hrel : relistens a (proj tr) = false)
    (hpa : probesAnswered a (proj tr) = false)
    (y : UInt32) (r2 : Threshold)
    (heo : earliestOutstanding a (proj tr) = some y)
    (hr2 : (thresholds cfg a tr y).2 = some r2)
    (hreach : r2ReachedAtTimeout a tr y t r2 = true)
    (hsyn : awaitingSynAck a (proj tr) = true → ∀ f, ordinaryRtoStallSince a tr y = some f → f + 180000 ≤ t) :
    let tr' : List (Entry M) := tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr' reopened (cookie := cookie) ∧
    NoPendingEndpointObligations cfg a tr' reopened (cookie := cookie) ∧
    ended (proj tr') = true ∧
    owedReplies a (proj tr') = [] ∧
    pendingAbort a (proj tr') = false ∧
    RetransmittedOnExpiry a tr' ∧
    ActiveOpenSentOk net a tr' := by
  have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ TickKind.r2Close.suffix M t)) := by
    rw [tickKind_proj]
    exact validTraceUntimed_snoc_closed_timeout cfgOf secret net tolPpm a (proj tr) t
      htr.2.2.2.2.1 (entry_time_le_of_proj ht) hne hnrst hnpab hnla hntw
  have hpair := endpointTraceUntimed_and_noPending_tick cfgOf secret net tolPpm cfg a tr reopened t
    .r2Close htr hno ht hnest (fun _ => hnab) hvalid'
    (fun h => by cases h) (fun _ => ⟨hutf, hrel, hpa, y, r2, heo, hr2, hreach, hsyn⟩)
    (fun h => by rcases h with h | h | h <;> cases h) (fun h => by cases h)
  have hproj : proj (tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted]) =
      proj tr ++ [.closed t .timeout] := tickKind_proj tr t .r2Close
  have hend : ended (proj (tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted])) = true := by
    rw [hproj]; exact ended_snoc_closed _ _ _
  have howed : owedReplies a (proj (tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted])) = [] := by
    rw [hproj]; exact owedReplies_snoc_closed _ _ _ _
  have hpab : pendingAbort a (proj (tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted])) = false := by
    rw [hproj]; exact pendingAbort_snoc_closed _ _ _ _
  exact ⟨hpair.1, hpair.2, hend, howed, hpab,
    fun _ _ _ _ _ => Or.inr (Or.inr hend),
    fun _ _ _ _ _ _ _ => Or.inr hend⟩

theorem endpointTraceUntimed_tick_rtoOnly {cookie : Bool}    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hnest : established a (proj tr) = false)
    (hutf : userTimeoutExpiredAt a tr t = false)
    (hnr2 : ∀ y, earliestRtoPosition a tr = some y →
      ∀ r2, (thresholds cfg a tr y).2 = some r2 → r2ReachedAtTimeout a tr y t r2 = true →
      probesAnswered a (proj tr) = true) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.timerExpired t]) reopened (cookie := cookie) ∧
    NoPendingEndpointObligations cfg a (tr ++ [.timerExpired t]) reopened (cookie := cookie) :=
  endpointTraceUntimed_and_noPending_tick cfgOf secret net tolPpm cfg a tr reopened t
    .rtoOnly htr hno ht hnest (fun h => by rcases h with h | h <;> cases h)
    (by rw [tickKind_proj]; exact htr.2.2.2.2.1)
    (fun h => by cases h) (fun h => by cases h) (fun _ => ⟨hutf, hnr2⟩) (fun h => by cases h)

theorem endpointTraceUntimed_tick_rtoR1Off {cookie : Bool}    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hnest : established a (proj tr) = false)
    (hutf : userTimeoutExpiredAt a tr t = false)
    (hnr2 : ∀ y, earliestRtoPosition a tr = some y →
      ∀ r2, (thresholds cfg a tr y).2 = some r2 → r2ReachedAtTimeout a tr y t r2 = true →
      probesAnswered a (proj tr) = true) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.timerExpired t, .negativeAdvice t]) reopened (cookie := cookie) ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.timerExpired t, .negativeAdvice t]) reopened (cookie := cookie) :=
  endpointTraceUntimed_and_noPending_tick cfgOf secret net tolPpm cfg a tr reopened t
    .rtoR1Off htr hno ht hnest (fun h => by rcases h with h | h <;> cases h)
    (by rw [tickKind_proj]; exact htr.2.2.2.2.1)
    (fun h => by cases h) (fun h => by cases h) (fun _ => ⟨hutf, hnr2⟩) (fun h => by cases h)

theorem endpointTraceUntimed_tick_rtoR1On {cookie : Bool}    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hnest : established a (proj tr) = false)
    (hutf : userTimeoutExpiredAt a tr t = false)
    (hnr2 : ∀ y, earliestRtoPosition a tr = some y →
      ∀ r2, (thresholds cfg a tr y).2 = some r2 → r2ReachedAtTimeout a tr y t r2 = true →
      probesAnswered a (proj tr) = true)
    (hr1 : ∃ y, outstanding (sndState a (proj tr)) y = true ∧
      reached a (tr ++ [.timerExpired t]) y t (thresholds cfg a tr y).1 = true ∧
      probesAnswered a (proj tr) = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.timerExpired t, .negativeAdvice t, .report t .excessiveRetransmission]) reopened (cookie := cookie) ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.timerExpired t, .negativeAdvice t, .report t .excessiveRetransmission]) reopened (cookie := cookie) :=
  endpointTraceUntimed_and_noPending_tick cfgOf secret net tolPpm cfg a tr reopened t
    .rtoR1On htr hno ht hnest (fun h => by rcases h with h | h <;> cases h)
    (by rw [tickKind_proj]; exact htr.2.2.2.2.1)
    (fun h => by cases h) (fun h => by cases h) (fun _ => ⟨hutf, hnr2⟩) (fun _ => hr1)

end TcpLayerTopHandshakeTickTrace
