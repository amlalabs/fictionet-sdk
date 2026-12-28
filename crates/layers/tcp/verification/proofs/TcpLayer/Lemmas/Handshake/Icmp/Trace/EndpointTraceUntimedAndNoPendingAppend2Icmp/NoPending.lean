import TcpProtoSpec.Progress
import TcpProtoSpec.WireRoundTrip
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Handshake.Icmp.Trace.ValidTraceUntimedSnocClosedAbort
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Log.ProbeTimedOut

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpTrace


namespace EndpointTraceUntimedAndNoPendingAppend2IcmpInternal

theorem noPending_append2_icmp
    {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (ie : IcmpError M) (closeRole : Option Bool) (e2 : Entry M)
    {cookie : Bool}
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (he2_kind : e2 = .report t (.icmp ie.ipv6 ie.type ie.code) ∨
      e2 = .wire (.closed t (icmpCloseCause closeRole)) ∨
      (∃ pc smss', congestionNow tr = some pc ∧ ie.sourceQuench = false ∧ ie.soft = false ∧
        e2 = .congestion t { pc with smss := smss' }) ∨
      (∃ limit, ie.soft = false ∧ e2 = .wire (.pathMtuReduced t limit)))
    (hrep_case : e2 = .report t (.icmp ie.ipv6 ie.type ie.code) →
      ie.sourceQuench = false ∧ ie.seqInFlight a (proj tr) = true)
    (habort_case : e2 = .wire (.closed t (icmpCloseCause closeRole)) →
      ie.hard = true ∧ ie.seqInFlight a (proj tr) = true) :
    NoPendingEndpointObligations cfg a (tr ++ [.icmp t ie, e2]) reopened (cookie := cookie) := by
  let e1 : Entry M := .icmp t ie
  let tr' : List (Entry M) := tr ++ [e1, e2]
  have hnr1 : e1.isReaction = false := rfl
  have he1_time : e1.time = t := rfl
  have he2_time : e2.time = t := by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hne_sent : ∀ x m, e1 ≠ .sent x m ∧ e2 ≠ .sent x m := fun x m =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_recv : ∀ x m, e1 ≠ .received x m ∧ e2 ≠ .received x m := fun x m =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_user : ∀ ti c, e1 ≠ .user ti c ∧ e2 ≠ .user ti c := fun ti c =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_timer : ∀ ti, e1 ≠ .timerExpired ti ∧ e2 ≠ .timerExpired ti := fun ti =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_probe : ∀ ti, e1 ≠ .probeExpired ti ∧ e2 ≠ .probeExpired ti := fun ti =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_loss : ∀ ti y, e1 ≠ .lossDetected ti y ∧ e2 ≠ .lossDetected ti y := fun ti y =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_rtt : ∀ ti r, e1 ≠ .rtt ti r ∧ e2 ≠ .rtt ti r := fun ti r =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_cwnd : ∀ ti, e1 ≠ .wire (.cwndReduced ti) ∧ e2 ≠ .wire (.cwndReduced ti) := fun ti =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_cl_fin : ∀ ti cl, (cl = .finished ∨ cl = .timeWaitDone ∨ cl = .handOff) →
      e1 ≠ .wire (.closed ti cl) ∧ e2 ≠ .wire (.closed ti cl) := fun ti cl hcl =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by
      rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · intro h; cases h
      · rcases hcl with rfl | rfl | rfl <;> cases closeRole <;> (intro h; cases h)
      · intro h; cases h
      · intro h; cases h)⟩
  have hne_cl_to : ∀ ti c, (c = .timeout ∨ c = .toListenTimeout) →
      e1 ≠ .wire (.closed ti c) ∧ e2 ≠ .wire (.closed ti c) := fun ti c hc =>
    ⟨(by dsimp only [e1]; intro h; cases h),
     (by
      rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · rcases hc with rfl | rfl <;> (intro h; cases h)
      · rcases hc with rfl | rfl <;> cases closeRole <;> (intro h; cases h)
      · rcases hc with rfl | rfl <;> (intro h; cases h)
      · rcases hc with rfl | rfl <;> (intro h; cases h))⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2, hNoProbe,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x m hi hact
    have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
    rw [getElem?_append2_lt hilt] at hi
    have := hNoReset i x m hi hact
    simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
  · intro i ti cl hi hfin
    have hilt := lt_of_getElem?_append2_ne hi (hne_cl_fin ti cl hfin).1.symm (hne_cl_fin ti cl hfin).2.symm
    rw [getElem?_append2_lt hilt] at hi
    have := hNoClosed i ti cl hi hfin
    simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
  · intro i x m hi hact
    dsimp only
    intro hest hfin uOff huo hcu hup
    have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
    rw [getElem?_append2_lt hilt] at hi
    rw [take_append2_le tr e1 e2 (by omega)] at hest hfin huo hcu hup ⊢
    obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, n, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
      by rwa [getElem?_append2_lt hklt], hn⟩
  · intro i ti ie' hi hsoft hinf hron
    by_cases hilt : i < tr.length
    · rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hinf hron
      have := hNoIcmp i ti ie' hi hsoft hinf hron
      simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
    · have hlen : i < tr.length + 2 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
      by_cases h1 : i = tr.length
      · subst h1; simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
      · have h2 : i = tr.length + 1 := by omega
        subst h2; rw [getElem?_append2_eq2] at hi
        rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hi
  · intro i ti hi hlv hph
    have hilt := lt_of_getElem?_append2_ne hi (hne_user ti .close).1.symm (hne_user ti .close).2.symm
    rw [getElem?_append2_lt hilt] at hi
    rw [take_append2_le tr e1 e2 (by omega)] at hlv hph ⊢
    obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
    simp only [tr', List.length_append, List.length_cons, List.length_nil]
    exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
  · intro i ti hi y heo r2 hr2 hreach hpa
    have hilt := lt_of_getElem?_append2_ne hi (hne_timer ti).1.symm (hne_timer ti).2.symm
    rw [getElem?_append2_lt hilt] at hi
    rw [take_append2_le tr e1 e2 (by omega)] at heo hr2 hreach hpa
    have := hNoR2 i ti hi y heo r2 hr2 hreach hpa
    simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
  · intro i ti hi r2 hr2 hreach hpa
    have hilt := hi.expired.elim (fun hi => lt_of_getElem?_append2_ne hi (hne_timer ti).1.symm (hne_timer ti).2.symm)
      fun hi => lt_of_getElem?_append2_ne hi (hne_probe ti).1.symm (hne_probe ti).2.symm
    rw [probeTimedOut_append hilt] at hi
    rw [take_append2_le tr e1 e2 (by omega)] at hr2 hreach hpa
    have := hNoProbe i ti hi r2 hr2 hreach hpa
    simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
  · intro i ti y hi hep
    have hilt := lt_of_getElem?_append2_ne hi (hne_loss ti y).1.symm (hne_loss ti y).2.symm
    rw [getElem?_append2_lt hilt] at hi
    rw [take_append2_le tr e1 e2 (by omega)] at hep ⊢
    obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, cv, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
      by rwa [getElem?_append2_lt hklt], hle⟩
  · intro i x m hi hrep
    have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
    rw [getElem?_append2_lt hilt] at hi
    rw [take_append2_le tr e1 e2 (by omega)] at hrep
    obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, cv, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
      by rwa [getElem?_append2_lt hklt], hle⟩
  · intro i ti y hi
    dsimp only
    intro hdisj
    have hilt := lt_of_getElem?_append2_ne hi (hne_loss ti y).1.symm (hne_loss ti y).2.symm
    rw [getElem?_append2_lt hilt] at hi
    rw [take_append2_le tr e1 e2 (by omega)] at hdisj ⊢
    obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
      by rwa [getElem?_append2_lt hklt], hpc, h1, h2, h3, h4⟩
  · intro i j s n x m hij hi hj hck hss honce hout hsampling
    have hjlt := lt_of_getElem?_append2_ne hj (hne_recv x m).1.symm (hne_recv x m).2.symm
    have hilt : i < tr.length := by omega
    rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
    rw [take_append2_le tr e1 e2 (by omega)] at hss
    rw [take_append2_le tr e1 e2 (by omega)] at honce
    rw [take_append2_le tr e1 e2 (by omega), take_append2_le tr e1 e2 (by omega)] at hout
    have hsamp := (rttSamplingPossible_append a tr [e1, e2] i j hjlt).mp hsampling
    obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hck hss honce hout hsamp
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hjlt], tk, r,
      by rwa [getElem?_append2_lt hklt]⟩
  · intro i ti hi hexp
    have hilt : i < tr.length := by
      rcases hi with hi | hi
      · exact lt_of_getElem?_append2_ne hi (hne_timer ti).1.symm (hne_timer ti).2.symm
      · exact lt_of_getElem?_append2_ne hi (hne_probe ti).1.symm (hne_probe ti).2.symm
    rw [getElem?_append2_lt hilt] at hi
    rw [take_append2_le tr e1 e2 (by omega)] at hexp
    have := hNoUtExp i ti hi hexp
    simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
  · intro i ti hi hexp
    have hilt := lt_of_getElem?_append2_ne hi (hne_cl_to ti .timeout (Or.inl rfl)).1.symm
      (hne_cl_to ti .timeout (Or.inl rfl)).2.symm
    rw [getElem?_append2_lt hilt] at hi
    rw [take_append2_le tr e1 e2 (by omega)] at hexp
    obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    refine ⟨k, tk, by rwa [getElem?_append2_lt hklt], ?_⟩
    rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
    · exact Or.inl (by rwa [inResponse_append2_le tr e1 e2 (by omega)])
    · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append2_lt (by omega)],
        by rwa [inResponse_append2_le tr e1 e2 (by omega)],
        by rwa [inResponse_append2_le tr e1 e2 (by omega)]⟩

end EndpointTraceUntimedAndNoPendingAppend2IcmpInternal

end TcpLayerTopHandshakeIcmpTrace
