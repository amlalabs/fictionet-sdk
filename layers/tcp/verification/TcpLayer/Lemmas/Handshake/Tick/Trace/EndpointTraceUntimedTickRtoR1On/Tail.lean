import TcpProtoSpec.SendStream
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTickTrace

def TickKind.suffix (M : Type) (t : Nat) : TickKind → List (Entry M)
  | .userTimeoutClose => [.wire (.closed t .timeout), .report t .userTimeout]
  | .r2Close => [.timerExpired t, .wire (.closed t .timeout), .report t .aborted]
  | .rtoOnly => [.timerExpired t]
  | .rtoR1Off => [.timerExpired t, .negativeAdvice t]
  | .rtoR1On => [.timerExpired t, .negativeAdvice t, .report t .excessiveRetransmission]

theorem tickKind_suffix_head {M : Type} (t : Nat) (k : TickKind) :
    ∃ e0 tail, k.suffix M t = e0 :: tail ∧ e0.isReaction = false := by
  cases k <;> exact ⟨_, _, rfl, rfl⟩

theorem tickKind_forall_mem {M : Type} {t : Nat} {k : TickKind} {P : Entry M → Prop}
    (h1 : P (.wire (.closed t .timeout))) (h2 : P (.report t .userTimeout))
    (h3 : P (.timerExpired t)) (h4 : P (.report t .aborted))
    (h5 : P (.negativeAdvice t)) (h6 : P (.report t .excessiveRetransmission)) :
    ∀ e ∈ k.suffix M t, P e := by
  intro e he
  cases k <;> simp only [TickKind.suffix, List.mem_cons, List.not_mem_nil, or_false] at he
  · rcases he with rfl | rfl; exact h1; exact h2
  · rcases he with rfl | rfl | rfl; exact h3; exact h1; exact h4
  · rcases he with rfl; exact h3
  · rcases he with rfl | rfl; exact h3; exact h5
  · rcases he with rfl | rfl | rfl; exact h3; exact h5; exact h6

theorem tickKind_mem_time {M : Type} {t : Nat} {k : TickKind} {e : Entry M}
    (he : e ∈ k.suffix M t) : e.time = t :=
  tickKind_forall_mem (P := fun x => x.time = t) rfl rfl rfl rfl rfl rfl e he

theorem tickKind_not_mem_misc {M : Type} (t : Nat) (k : TickKind) :
    (∀ x m, Entry.sent x m ∉ k.suffix M t) ∧
    (∀ x m, Entry.received x m ∉ k.suffix M t) ∧
    (∀ ti c, Entry.user ti c ∉ k.suffix M t) ∧
    (∀ ti c er, Entry.refused ti c er ∉ k.suffix M t) ∧
    (∀ ti ie, Entry.icmp ti ie ∉ k.suffix M t) ∧
    (∀ ti y, Entry.lossDetected ti y ∉ k.suffix M t) ∧
    (∀ ti cv, Entry.congestion ti cv ∉ k.suffix M t) ∧
    (∀ ti r, Entry.rtt ti r ∉ k.suffix M t) ∧
    (∀ ti, Entry.rttCleared ti ∉ k.suffix M t) ∧
    (∀ ti, Entry.wire (.cwndReduced ti) ∉ k.suffix M t) ∧
    (∀ ti cl, cl ≠ .timeout → Entry.wire (.closed ti cl) ∉ k.suffix M t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    cases k <;> simp [TickKind.suffix] <;> try (intro _ _ hne _; exact hne)

theorem tickKind_proj {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind) :
    proj (tr ++ k.suffix M t) =
      match k with
      | .userTimeoutClose | .r2Close => proj tr ++ [.closed t .timeout]
      | .rtoOnly | .rtoR1Off | .rtoR1On => proj tr := by
  cases k <;> simp [TickKind.suffix, proj, List.filterMap_append, Entry.event?, List.filterMap]


theorem endpointTraceUntimed_and_noPending_tick_tail {cookie : Bool}    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (kind : TickKind)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (_ht : ∀ x ∈ tr, x.time ≤ t)
    (hnest : established a (proj tr) = false)
    (_hnab : (kind = .userTimeoutClose ∨ kind = .r2Close) → tr.any Entry.abortCall = false)
    (_hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ kind.suffix M t)))
    (hut_close : kind = .userTimeoutClose →
      probesAnswered a (proj tr) = false ∧
      ∃ ms y f, userTimeoutNow tr = some ms ∧ earliestOutstanding a (proj tr) = some y ∧
        (relistens a (proj tr) = false ∨ 0 < retransmissionTimeouts a tr y) ∧
        stalledSince a tr y = some f ∧ f + ms ≤ t)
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
    (AbortCloseOk net (cfgOf secret) a (tr ++ kind.suffix M t) (if (cfgOf secret).keepAliveAbortRst then some cfg else none) ∧
      RefusedOk net a (tr ++ kind.suffix M t) reopened ∧ CloseCallOk a (tr ++ kind.suffix M t) reopened ∧
      LossDetectedOk a (tr ++ kind.suffix M t) ∧ SynRequiresOpenOk a (tr ++ kind.suffix M t) reopened ∧
      UserTimeoutOk a (tr ++ kind.suffix M t) ∧ ReportSoundOk cfg a (tr ++ kind.suffix M t) ∧
      TimestampOfferOkWith (fun _ => []) a (tr ++ kind.suffix M t) reopened ∧
      ChallengeThrottleOk (cfgOf secret) cfg a (tr ++ kind.suffix M t) ∧
      IsnClockDrivenOkWith false cookie net (cfgOf secret) a (tr ++ kind.suffix M t) reopened ∧
      OrphanCloseOk cfg a (tr ++ kind.suffix M t)) ∧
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
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- AbortCloseOk
    · intro i ti hi
      have hilt := lt_of_getElem?_append_not_mem hi
        (hmisc.2.2.2.2.2.2.2.2.2.2 ti .abort (by intro h; cases h))
      rw [getElem?_append_lt hilt] at hi
      rcases hAbortClose i ti hi with
        ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
        ⟨j, hji, tj, ie', hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩ | ⟨cfg', hcfg', hka⟩
      · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_append_lt (by omega)]⟩
      · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [getElem?_append_lt (by omega)], hrec,
          by rw [htxs_eq]; exact ht1, by rw [hrxs_eq]; exact hr1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie', by rwa [getElem?_append_lt (by omega)], hhard,
          by rwa [take_append_le tr suf (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_append_lt (by omega)],
          by rwa [take_append_le tr suf (by omega), take_append_le tr suf (by omega)]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_append_lt (by omega)]⟩))))
      · have hjl := TcpProtoSpec.lt_of_inResponse hji
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,
          by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [getElem?_append_lt (by omega)],
          by rwa [take_append_le tr suf (by omega)]⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cfg', hcfg',
          keepAliveAbortCause_append_right (hlt := by omega) hka⟩)))))
    -- RefusedOk
    · exact htriv_suf hRefused
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi
          (hmisc.2.2.2.2.2.2.2.2.2.2 ti .userClose (by intro h; cases h))
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.1 ti .close)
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
    -- LossDetectedOk, SynRequiresOpenOk
    · exact htriv_suf hLossDet
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    · exact htriv_suf hSynReq
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · by_cases hilt : i < tr.length
        · rw [getElem?_append_lt hilt] at hi
          rw [take_append_le tr suf (by omega)] at hexp
          have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
            have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt],
              fun j hij hjk x m => by rw [getElem?_append_lt (by omega)]; exact hns j hij hjk x m⟩
          · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
            have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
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
            simp only [Nat.sub_self, suf, TickKind.suffix, List.getElem?_cons_zero, Option.some.injEq,
              Entry.timerExpired.injEq] at hi
            subst ti
            rw [take_append_le tr suf (Nat.le_refl _), List.take_length, (hr2_close rfl).1] at hexp
            cases hexp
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
            rw [take_append_le tr suf (Nat.le_refl _), List.take_length, (hrto_live (by simp)).1] at hexp
            cases hexp
      · by_cases hilt : i < tr.length
        · rw [getElem?_append_lt hilt] at hi
          rw [take_append_le tr suf (by omega)] at hexp
          obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          refine ⟨k, tk, by rwa [getElem?_append_lt hklt], ?_⟩
          rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
          · exact Or.inl (by rwa [inResponse_append_le tr suf (by omega)])
          · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append_lt (by omega)],
              by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [inResponse_append_le tr suf (by omega)]⟩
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
            exact ⟨tr.length + 1, t,
              by simp [tr', suf, TickKind.suffix, List.getElem?_append_right],
              Or.inl (inResponse_next tr' tr.length)⟩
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
            have htk : tr'.take (tr.length + 1) = tr ++ [.timerExpired t] := by
              dsimp only [tr', suf, TickKind.suffix]
              rw [List.take_append, List.take_of_length_le (by omega)]
              simp
            rw [htk] at hexp
            have hut_eq : userTimeoutNow (tr ++ [.timerExpired t]) = userTimeoutNow tr := by
              unfold userTimeoutNow
              rw [settings_read_snoc_nonUser {} tr (.timerExpired t) (fun _ _ h => nomatch h)]
            have hutf := (hr2_close rfl).1
            have hrel_f := (hr2_close rfl).2.1
            unfold userTimeoutExpiredAt at hexp hutf
            rw [proj_snoc_none tr (.timerExpired t) rfl, hut_eq, hrel_f] at hexp
            rw [hrel_f] at hutf
            cases hms : userTimeoutNow tr with
            | none => simp [hms] at hexp
            | some ms =>
              cases heo : earliestOutstanding a (proj tr) with
              | none => simp [hms, heo] at hexp
              | some y =>
                have hout := outstanding_of_earliestOutstanding heo
                rw [hms, heo] at hexp hutf
                dsimp only at hexp hutf
                simp only [Bool.not_false, Bool.true_or, Bool.true_and] at hexp hutf
                rw [stalledSince_snoc_none a tr (.timerExpired t) rfl (fun _ _ h => by cases h)
                  (fun _ _ h => by cases h) y hout] at hexp
                rw [hutf] at hexp; cases hexp
          | rtoOnly | rtoR1Off | rtoR1On =>
            have hm := List.mem_of_getElem? hi; simp [suf, TickKind.suffix] at hm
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
          rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
            ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x, m, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], hact⟩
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
          obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
          exact ⟨j, x, m, hji, by rwa [hre_eq j (by omega)],
            by rwa [getElem?_append_lt (by omega)], hact,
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
        cases kind with
        | userTimeoutClose =>
          have hidx : i = tr.length + 1 := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · rw [h0] at hi; simp [suf, TickKind.suffix] at hi
            · omega
          subst hidx
          rw [show tr.length + 1 - tr.length = 1 by omega] at hi
          simp only [suf, TickKind.suffix, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨hpa, ms, y, f, hms, heo, hho, hst, hle⟩ := hut_close rfl
          refine Or.inr ⟨tr.length, t, inResponse_next tr' tr.length,
            by simp [tr', suf, TickKind.suffix, List.getElem?_append_right], ?_⟩
          rw [take_append_le tr suf (Nat.le_refl _), List.take_length]
          unfold userTimeoutExpiredAt
          rcases hho with hrel | hcnt
          · simp [hpa, hms, heo, hst, hle, hrel]
          · simp [hpa, hms, heo, hst, hle, hcnt]
        | r2Close =>
          have hidx : i = tr.length + 2 := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · rw [h0] at hi; simp [suf, TickKind.suffix] at hi
            · by_cases h1 : i - tr.length = 1
              · rw [h1] at hi; simp [suf, TickKind.suffix] at hi
              · omega
          subst hidx
          rw [show tr.length + 2 - tr.length = 2 by omega] at hi
          simp only [suf, TickKind.suffix, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact Or.inr (Or.inr (Or.inl ⟨tr.length + 1, t, inResponse_next tr' (tr.length + 1),
            by simp [tr', suf, TickKind.suffix, List.getElem?_append_right]⟩))
        | rtoOnly | rtoR1Off =>
          have hm := List.mem_of_getElem? hi; simp [suf, TickKind.suffix] at hm
        | rtoR1On =>
          have hidx : i = tr.length + 2 := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · rw [h0] at hi; simp [suf, TickKind.suffix] at hi
            · by_cases h1 : i - tr.length = 1
              · rw [h1] at hi; simp [suf, TickKind.suffix] at hi
              · omega
          subst hidx
          rw [show tr.length + 2 - tr.length = 2 by omega] at hi
          simp only [suf, TickKind.suffix, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨y, hout, hreach, hpa⟩ := hr1_on rfl
          have htk : tr'.take (tr.length + 2) = (tr ++ [.timerExpired t]) ++ [.negativeAdvice t] := by
            dsimp only [tr', suf, TickKind.suffix]
            rw [List.take_append, List.take_of_length_le (by omega)]
            simp [List.append_assoc]
          refine ⟨y, ?_, ?_, ?_⟩
          · rw [htk, proj_snoc_none _ (.negativeAdvice t) rfl, proj_snoc_none _ (.timerExpired t) rfl]
            exact Or.inl hout
          · rw [htk]
            have hout1 : outstanding (sndState a (proj (tr ++ [.timerExpired t]))) y = true := by
              rw [proj_snoc_none tr (.timerExpired t) rfl]; exact hout
            rw [thresholds_snoc_none cfg a _ (.negativeAdvice t) rfl (fun _ _ h => by cases h)
                (fun _ _ _ h => by cases h) y,
              thresholds_snoc_none cfg a tr (.timerExpired t) rfl (fun _ _ h => by cases h)
                (fun _ _ _ h => by cases h) y,
              reached_snoc_none a _ (.negativeAdvice t) rfl (fun _ _ h => by cases h)
                (fun _ _ h => by cases h) (fun _ h => by cases h)
                (fun _ _ _ h => by cases h) y t _ hout1]
            exact hreach
          · rw [htk, proj_snoc_none _ (.negativeAdvice t) rfl, proj_snoc_none _ (.timerExpired t) rfl]
            exact hpa
    · exact timestampOfferOk_append
        (fun e member => ⟨fun x m same => (hmisc.1 x m (same ▸ member)).elim,
          fun x m same => hmisc.2.1 x m (same ▸ member)⟩) hTsOffer
    · exact TcpLayerTopHandshakeReclaim.property_append_of_snoc hChallenge
        (fun _ e member prior => ChallengeThrottleOk.snoc_nonReceive prior ((fun x m eq => hmisc.2.1 x m (eq ▸ member))))
    · refine ⟨TcpLayerTopHandshakeReclaim.property_append_of_snoc (P := fun q => IsnClockDrivenOkWith false cookie net (cfgOf secret) a q reopened) hIsn.1
        (fun _ e member prior => IsnClockDrivenOkWith.snoc_nonSend prior ((fun x m eq => hmisc.1 x m (eq ▸ member)))), hIsn.2.append ?_⟩
      cases kind <;> simp [suf, TickKind.suffix]
  -- NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. reset recv
    · intro i x m hi hact
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
      rw [getElem?_append_lt hilt] at hi
      have := hNoReset i x m hi hact
      simp only [tr', List.length_append]; omega
    -- 2. closed finished/timeWaitDone
    · intro i ti cl hi hfin
      have hne_to : cl ≠ .timeout := by rcases hfin with rfl | rfl | rfl <;> intro h <;> cases h
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2.2.2 ti cl hne_to)
      rw [getElem?_append_lt hilt] at hi
      have := hNoClosed i ti cl hi hfin
      simp only [tr', List.length_append]; omega
    -- 3. urgent
    · intro i x m hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hn⟩
    -- 4. icmp
    · intro i ti ie' hi hsoft hinf hron
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti ie')
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hinf hron
      have := hNoIcmp i ti ie' hi hsoft hinf hron
      simp only [tr', List.length_append]; omega
    -- 5. user close
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.1 ti .close)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [tr', List.length_append]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    -- 6. R2 timerExpired
    · intro i ti hi y heo r2 hr2 hreach hpa
      by_cases hilt : i < tr.length
      · rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at heo hr2 hreach hpa
        have := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        simp only [tr', List.length_append]; omega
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
          simp [tr', suf, TickKind.suffix]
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
    -- 7. lossDetected 1
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hle⟩
    -- 8. repairs
    · intro i x m hi hrep
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hle⟩
    -- 9. lossDetected 2
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hpc, h1, h2, h3, h4⟩
    -- 10. RTT per RTT
    · intro i j s n x m hij hi hj hck hss honce hout hsampling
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
    -- 11. userTimeout timerExpired
    · intro i ti hi hexp
      by_cases hilt : i < tr.length
      · rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hexp
        have := hNoUtExp i ti hi hexp
        simp only [tr', List.length_append]; omega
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
          simp only [Nat.sub_self, suf, TickKind.suffix, List.getElem?_cons_zero, Option.some.injEq,
            Entry.timerExpired.injEq] at hi
          subst ti
          rw [take_append_le tr suf (Nat.le_refl _), List.take_length, (hr2_close rfl).1] at hexp
          cases hexp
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
          rw [take_append_le tr suf (Nat.le_refl _), List.take_length, (hrto_live (by simp)).1] at hexp
          cases hexp
    -- 12. userTimeout closed
    · intro i ti hi hexp
      by_cases hilt : i < tr.length
      · rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [getElem?_append_lt hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_append_le tr suf (by omega)])
        · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append_lt (by omega)],
            by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [inResponse_append_le tr suf (by omega)]⟩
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
          exact ⟨tr.length + 1, t,
            by simp [tr', suf, TickKind.suffix, List.getElem?_append_right],
            Or.inl (inResponse_next tr' tr.length)⟩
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
          have htk : tr'.take (tr.length + 1) = tr ++ [.timerExpired t] := by
            dsimp only [tr', suf, TickKind.suffix]
            rw [List.take_append, List.take_of_length_le (by omega)]
            simp
          rw [htk] at hexp
          have hut_eq : userTimeoutNow (tr ++ [.timerExpired t]) = userTimeoutNow tr := by
            unfold userTimeoutNow
            rw [settings_read_snoc_nonUser {} tr (.timerExpired t) (fun _ _ h => nomatch h)]
          have hutf := (hr2_close rfl).1
          have hrel_f := (hr2_close rfl).2.1
          unfold userTimeoutExpiredAt at hexp hutf
          rw [proj_snoc_none tr (.timerExpired t) rfl, hut_eq, hrel_f] at hexp
          rw [hrel_f] at hutf
          cases hms : userTimeoutNow tr with
          | none => simp [hms] at hexp
          | some ms =>
            cases heo : earliestOutstanding a (proj tr) with
            | none => simp [hms, heo] at hexp
            | some y =>
              have hout := outstanding_of_earliestOutstanding heo
              rw [hms, heo] at hexp hutf
              dsimp only at hexp hutf
              simp only [Bool.not_false, Bool.true_or, Bool.true_and] at hexp hutf
              rw [stalledSince_snoc_none a tr (.timerExpired t) rfl (fun _ _ h => by cases h)
                (fun _ _ h => by cases h) y hout] at hexp
              rw [hutf] at hexp; cases hexp
        | rtoOnly | rtoR1Off | rtoR1On =>
          have hm := List.mem_of_getElem? hi; simp [suf, TickKind.suffix] at hm

/-! ## Public tick trace preservation theorems -/

end TcpLayerTopHandshakeTickTrace
