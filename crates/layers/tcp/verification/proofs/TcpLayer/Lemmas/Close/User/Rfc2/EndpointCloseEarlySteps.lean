import TcpLayer.Lemmas.Close.User.Rfc2.EndpointCloseEarlySteps.Core
import TcpLayer.Lemmas.Log.ProbeTimedOut

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim TcpLayerTopCloseUserRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseUserRfc2


open EndpointCloseEarlyInternal

private theorem noPending_other_snoc {cookie : Bool} {M : Type}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)} {e : Entry M}
    (hre_pres : ∀ j < tr.length, (∀ t0, tr[j]? ≠ some (.wire (.closed t0 .userClose))) →
      reactionEnd (tr ++ [e]) j = reactionEnd tr j)
    (hne_recv : ∀ x m, e ≠ .received x m)
    (hne_tim : ∀ ti, e ≠ .timerExpired ti)
    (hne_probe : ∀ ti, e ≠ .probeExpired ti)
    (hne_icmp : ∀ ti ie, e ≠ .icmp ti ie)
    (hne_loss : ∀ ti y, e ≠ .lossDetected ti y)
    (hne_cl_to : ∀ ti, e ≠ .wire (.closed ti .timeout))
    (hne_cl_fin : ∀ ti c, (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff) → e ≠ .wire (.closed ti c))
    (hno : NoPendingOther cfg a tr cookie) :
    NoPendingOther cfg a (tr ++ [e]) cookie := by
  set tr' := tr ++ [e]
  obtain ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoR2, hNoProbe, hNoLoss1, hNoRepairs,
    hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩ := hno
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro i ti hi r2 hr2 hreach hpa
    have hilt := hi.expired.elim (fun hi => lt_of_getElem?_snoc_ne hi (hne_tim ti).symm)
      fun hi => lt_of_getElem?_snoc_ne hi (hne_probe ti).symm
    rw [probeTimedOut_append hilt] at hi
    rw [take_snoc_le tr e (by omega)] at hr2 hpa
    rw [take_snoc_le tr e (by omega)] at hreach
    have := hNoProbe i ti hi r2 hr2 hreach hpa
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
  · intro i j s n x m hij hi hj hck hss honce hout hsampling
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hss honce
    rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
    have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
    obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hck hss honce hout hsamp
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, hik, by rwa [hre_pres j hjlt (fun _ h => by rw [hj] at h; cases h)], tk, r,
      by rwa [getElem?_snoc_lt hklt]⟩
  · intro i ti hi hexp
    have hilt : i < tr.length := by
      rcases hi with hi | hi
      · exact lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      · exact lt_of_getElem?_snoc_ne hi (hne_probe ti).symm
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
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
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
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened offer handed cookie ∧
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened offer handed cookie ∧
    (queued a tr = 0 → NoPendingEndpointObligations cfg a tr2 reopened (cookie := cookie)) ∧
    (0 < queued a tr →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr3 reopened offer handed cookie ∧
      NoPendingEndpointObligations cfg a tr3 reopened (cookie := cookie)) := by
  intro tr1 tr2 tr3
  have hno_other0 : NoPendingOther cfg a tr cookie := by
    obtain ⟨h0, h1, h2, h3, _, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hno
    exact ⟨h0, h1, h2, h3, h5, h6, h7, h8, h9, h10, h11, h12⟩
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
  have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened offer handed cookie :=
    endpoint_snoc_close_early_core cfgOf secret net tolPpm cfg a tr reopened t (.user t .close)
      (Or.inl rfl) htr hno_other0 htime hvalid1
      hre1
      (fun _ => ⟨hlive, hnoclose⟩) (fun h => by cases h) (fun _ => hno.2.2.2.2.1)
      (fun h => by cases h) (fun h => by cases h)
  have hno_other1 := noPending_other_snoc (cfg := cfg) (a := a) (tr := tr)
    (e := .user t .close) hre1 (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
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
  have htr2 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened offer handed cookie :=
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
    (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ hc h => by rcases hc with rfl | rfl | rfl <;> cases h) hno_other1
  refine ⟨htr1, htr2, ?_, ?_⟩
  · -- NoPendingEndpointObligations on tr2 when `queued a tr = 0`
    intro hq0
    obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hno_other2
    refine ⟨h0, h1, h2, h3, ?_, h5, h6, h7, h8, h9, h10, h11, h12⟩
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
    have htr3 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr3 reopened offer handed cookie :=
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
      (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ _ h => by cases h) hno_other2
    obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hno_other3
    refine ⟨htr3, h0, h1, h2, h3, ?_, h5, h6, h7, h8, h9, h10, h11, h12⟩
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

#print axioms TcpLayerTopCloseUserRfc2.endpoint_close_early_steps

end TcpLayerTopCloseUserRfc2
