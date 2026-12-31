import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Deps.Clock
import LinkLayer.Top.Deps.SilentAt.Missed
import LinkLayer.Record.Clause.Calls

/-! # `silentAt_step_preserves_not_overdue`: Neighbor Cache collection -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

/-- Collecting a Neighbor Cache entry. -/
theorem silentAt_step_preserves_not_overdue_collect {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {t0 : Nat} {a : Ip6}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.collect t0 a) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.collect t0 a))
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ Late c q.nd t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ Late c q'.nd t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  have ht := hsil.time_eq
  have hm_false : ∀ m, _root_.Link.Calls.missedAt c q.nd t m → m = false :=
    silentAt_step_preserves_not_overdue_missed hnm hnod
  have ht0 : t0 = t := by
    rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
    exact h
  subst t0
  replace hstep := LinkStep.collect_iff.mp hstep
  obtain ⟨en, m, hstep⟩ := hstep
  have hc := hstep.cache_eq
  have hreach := hstep.collectable
  have hm := hstep.missed
  obtain rfl := hstep.next
  have hmatch' : OwedNsMatchesCache ({ q.nd.setEntry t a none false with missedDeadline := m }) := by
    refine ⟨?_, ?_⟩
    · intro x act hx
      simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hx
      by_cases hxa : x = a
      · subst hxa; simp at hx
      · simp only [_root_.Link.Calls.NdState.setEntry, hxa, ↓reduceIte]
        exact hmatch.1 x act hx.1
    · intro x en hca hr hnm' hnu'
      by_cases hxa : x = a
      · subst hxa; simp [_root_.Link.Calls.NdState.setEntry] at hca
      · simp only [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.unsendableBase, hxa,
          false_and, ↓reduceIte] at hca ⊢
        exact hmatch.2 x en hca hr
          (fun h => hnm' (List.mem_filter.mpr ⟨h, by simp [hxa]⟩))
          (fun h => hnu' (List.mem_filter.mpr ⟨h, by simp [hxa]⟩))
  refine ⟨hm_false m hm, ?_, hnd_own, hmatch'⟩
  intro hod; apply hnod; refine ⟨hod.1, ?_⟩
  rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act, hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
  · exact Or.inl h1
  · right; left
    by_cases hxa : x = a
    · subst hxa; simp [_root_.Link.Calls.NdState.setEntry] at hcx
    · simp [_root_.Link.Calls.NdState.setEntry, hxa] at hcx hcas
      exact ⟨x, en', hcx, hcas⟩
  · right; right; left
    simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem
    by_cases hxa : x = a
    · subst hxa; simp at hmem
    · exact ⟨x, act, hmem.1, by simpa [_root_.Link.Calls.NdState.unsendableBase, _root_.Link.Calls.NdState.Moved, _root_.Link.Calls.NdState.setEntry, hxa] using hlt⟩
  · right; right; right; left
    refine ⟨sol, hsol, hany, ?_, hlt⟩
    rcases hready with hu0 | hres
    · exact Or.inl hu0
    · right
      by_cases hxa : sol.ip.src = a
      · subst hxa; simp [_root_.Link.Calls.NdState.setEntry] at hres
      · simpa [_root_.Link.Calls.NdState.setEntry, hxa] using hres
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- Evicting a Neighbor Cache entry. -/
theorem silentAt_step_preserves_not_overdue_evict {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {t0 : Nat} {cl : _root_.Link.Calls.EvictClaim} {a : Ip6}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.evict t0 cl a) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.evict t0 cl a))
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ Late c q.nd t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ Late c q'.nd t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  have ht := hsil.time_eq
  have hm_false : ∀ m, _root_.Link.Calls.missedAt c q.nd t m → m = false :=
    silentAt_step_preserves_not_overdue_missed hnm hnod
  have ht0 : t0 = t := by
    rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
    exact h
  subst t0
  replace hstep := LinkStep.evict_iff.mp hstep
  obtain ⟨m, hstep⟩ := hstep
  have hm := hstep.missed
  have hmf : m = false := hm_false m hm
  have hset_pres : ∀ (up : List _root_.Link.Calls.Up),
      let nd' : _root_.Link.Calls.NdState :=
        { q.nd.setEntry t a none false with owedUp := up, missedDeadline := m }
      nd'.missedDeadline = false ∧ ¬ Late c nd' t ∧
        (nd'.own.map (·.address)).Nodup ∧ OwedNsMatchesCache nd' := by
    intro up
    refine ⟨hmf, ?_, hnd_own, ?_⟩
    · intro hod; apply hnod; refine ⟨hod.1, ?_⟩
      rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act, hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
      · exact Or.inl h1
      · right; left
        by_cases hxa : x = a
        · subst hxa; simp [_root_.Link.Calls.NdState.setEntry] at hcx
        · simp [_root_.Link.Calls.NdState.setEntry, hxa] at hcx hcas
          exact ⟨x, en', hcx, hcas⟩
      · right; right; left
        simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem
        by_cases hxa : x = a
        · subst hxa; simp at hmem
        · exact ⟨x, act, hmem.1, by simpa [_root_.Link.Calls.NdState.unsendableBase, _root_.Link.Calls.NdState.Moved, _root_.Link.Calls.NdState.setEntry, hxa] using hlt⟩
      · right; right; right; left
        refine ⟨sol, hsol, hany, ?_, hlt⟩
        rcases hready with hu0 | hres
        · exact Or.inl hu0
        · right
          by_cases hxa : sol.ip.src = a
          · subst hxa; simp [_root_.Link.Calls.NdState.setEntry] at hres
          · simpa [_root_.Link.Calls.NdState.setEntry, hxa] using hres
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    · refine ⟨?_, ?_⟩
      · intro x act hx
        simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hx
        by_cases hxa : x = a
        · subst hxa; simp at hx
        · simp only [_root_.Link.Calls.NdState.setEntry, hxa, ↓reduceIte]
          exact hmatch.1 x act hx.1
      · intro x en hca hr hnm' hnu'
        by_cases hxa : x = a
        · subst hxa; simp [_root_.Link.Calls.NdState.setEntry] at hca
        · simp only [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.unsendableBase, hxa,
            false_and, ↓reduceIte] at hca ⊢
          exact hmatch.2 x en hca hr
            (fun h => hnm' (List.mem_filter.mpr ⟨h, by simp [hxa]⟩))
            (fun h => hnu' (List.mem_filter.mpr ⟨h, by simp [hxa]⟩))
  have hb := hstep.body
  cases cl with
  | peer | send =>
    rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hset_pres (q.nd.setEntry t a none false).owedUp
    · exact ⟨hmf, hnod, hnd_own, hmatch⟩
  | router =>
    rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hset_pres (q.nd.setEntry t a none false).owedUp
    · exact hset_pres ((q.nd.setEntry t a none false).owedUp ++ [.unreachable a.toList false])
    · exact ⟨hmf, hnod, hnd_own, hmatch⟩

/-- Refreshing the queued link-layer address of a solicited reply. -/
theorem silentAt_step_preserves_not_overdue_retargetNa {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {sol : _root_.Link.Calls.Solicited} {mac : Mac}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.retargetNa sol mac) q')
    (_hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.retargetNa sol mac))
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ Late c q.nd t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ Late c q'.nd t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  replace hstep := LinkStep.retargetNa_iff.mp hstep
  obtain ⟨pre, post, hstep⟩ := hstep
  have hsplit := hstep.owed_split
  obtain rfl := hstep.next
  refine ⟨hnm, ?_, hnd_own, hmatch⟩
  intro hod; apply hnod; refine ⟨hod.1, ?_⟩
  rcases hod.2 with h1 | h2 | h3 | ⟨s', hs', hany, hready, hlt⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · right; right; right; left
    have hmem : s' ∈ pre ++ post ∨ s' = { sol with replyMac := some mac } := by
      simp only [List.mem_append, List.mem_cons] at hs' ⊢
      rcases hs' with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr h)
    rcases hmem with hpp | rfl
    · have hs'_q : s' ∈ q.nd.owedNa := by
        rw [hsplit]; simp only [List.mem_append, List.mem_cons] at hpp ⊢
        exact hpp.elim Or.inl (fun h => Or.inr (Or.inr h))
      exact ⟨s', hs'_q, hany, hready, hlt⟩
    · have hsol_q : sol ∈ q.nd.owedNa := by rw [hsplit]; simp
      exact ⟨sol, hsol_q, hany, hready, hlt⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

end LinkLayerTop
