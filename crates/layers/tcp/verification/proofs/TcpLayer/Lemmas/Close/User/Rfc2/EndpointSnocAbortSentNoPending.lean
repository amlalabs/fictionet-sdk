import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Close.User.Rfc2.RangeFilterSnoc
import TcpLayer.Lemmas.Log.ProbeTimedOut

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim TcpLayerTopCloseUserRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseUserRfc2

/-- Appending a `.sent` entry immediately after `.user t .abort`
(`tr = pre ++ [.user t .abort]`) preserves `NoPendingEndpointObligations`. -/
theorem noPending_snoc_abort_sent {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (pre : List (Entry M)) (reopened : Bool) (t : Nat) (tx : Tx) (more : SendMore) {cookie : Bool}
    (hno : NoPendingEndpointObligations cfg a (pre ++ [.user t .abort]) reopened (cookie := cookie)) :
    NoPendingEndpointObligations cfg a (pre ++ [.user t .abort] ++ [.sent tx more]) reopened
      (cookie := cookie) := by
  set tr := pre ++ [Entry.user t .abort]
  set tr' := tr ++ [Entry.sent tx more]
  have htr_len : tr.length = pre.length + 1 := by simp [tr]
  have hlast_at : tr[pre.length]? = some (.user t .abort) := by simp [tr]
  have hre_eq : ∀ j, j < pre.length → reactionEnd tr' j = reactionEnd tr j := fun j hj =>
    reactionEnd_snoc_of_last_nonReaction pre (.user t .abort) (.sent tx more) rfl hj
  have hne_recv : ∀ x m, (Entry.sent tx more : Entry M) ≠ .received x m := fun _ _ h => by cases h
  have hne_user : ∀ ti c, (Entry.sent tx more : Entry M) ≠ .user ti c := fun _ _ h => by cases h
  have hne_tim : ∀ ti, (Entry.sent tx more : Entry M) ≠ .timerExpired ti := fun _ h => by cases h
  have hne_probe : ∀ ti, (Entry.sent tx more : Entry M) ≠ .probeExpired ti := fun _ h => by cases h
  have hne_icmp : ∀ ti ie, (Entry.sent tx more : Entry M) ≠ .icmp ti ie := fun _ _ h => by cases h
  have hne_loss : ∀ ti y, (Entry.sent tx more : Entry M) ≠ .lossDetected ti y := fun _ _ h => by cases h
  have hne_cl : ∀ ti c, (Entry.sent tx more : Entry M) ≠ .wire (.closed ti c) := fun _ _ h => by cases h
  have hlt_pre : ∀ j e0, j < tr.length → tr[j]? = some e0 → e0 ≠ .user t .abort → j < pre.length := by
    intro j e0 hj hje hne0
    by_contra hge
    have heq : j = pre.length := by omega
    subst heq; rw [hlast_at] at hje; cases hje; exact hne0 rfl
  obtain ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2, hNoProbe, hNoLoss1, hNoRepairs,
    hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩ := hno
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro i ti hi r2 hr2 hreach hpa
    have hilt := hi.expired.elim (fun hi => lt_of_getElem?_snoc_ne hi (hne_tim ti).symm)
      fun hi => lt_of_getElem?_snoc_ne hi (hne_probe ti).symm
    rw [probeTimedOut_append hilt] at hi
    rw [take_snoc_le tr _ (by omega)] at hr2 hpa
    rw [take_snoc_le tr _ (by omega)] at hreach
    have := hNoProbe i ti hi r2 hr2 hreach hpa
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
  · intro i j s n x m hij hi hj hck hss honce hout hsampling
    have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr _ (by omega)] at hss honce
    rw [take_snoc_le tr _ (by omega), take_snoc_le tr _ (by omega)] at hout
    have hsamp := (rttSamplingPossible_append a tr [.sent tx more] i j hjlt).mp hsampling
    obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hck hss honce hout hsamp
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    have hjpre := hlt_pre j (.received x m) hjlt hj (by intro h; cases h)
    exact ⟨k, hik, by rwa [hre_eq j hjpre], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
  · intro i ti hi hexp
    have hilt : i < tr.length := by
      rcases hi with hi | hi
      · exact lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      · exact lt_of_getElem?_snoc_ne hi (hne_probe ti).symm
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

end TcpLayerTopCloseUserRfc2
