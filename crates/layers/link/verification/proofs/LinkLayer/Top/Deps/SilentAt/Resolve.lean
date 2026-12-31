import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Deps.Clock
import LinkLayer.Top.Deps.SilentAt.Missed
import LinkLayer.Record.Clause.Calls

/-! # `silentAt_step_preserves_not_overdue`: the start of address resolution -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

/-- The start of address resolution. -/
theorem silentAt_step_preserves_not_overdue_resolve {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {t0 : Nat} {a : Ip6}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.resolve t0 a) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.resolve t0 a))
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
  replace hstep := LinkStep.resolve_iff.mp hstep
  obtain ⟨m, hstep⟩ := hstep
  have hca := hstep.uncached
  have hm := hstep.missed
  obtain rfl := hstep.next
  have hmatch' : OwedNsMatchesCache ({ (q.nd.setEntry t a (_root_.Link.Nd.Host.nudStep none (.send (q.nd.routers a).isSome)).1 false).act a (_root_.Link.Nd.Host.nudStep none (.send (q.nd.routers a).isSome)).2 with missedDeadline := m }) := by
    refine ⟨?_, ?_⟩
    · intro x act' hx
      simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        _root_.Link.Nd.Host.nudStep, List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq] at hx ⊢
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte]
        rcases hx with ⟨_, hcond⟩ | ⟨a1, ⟨ha1_m, _⟩, -, rfl⟩
        · cases act' <;> simp at hcond
          exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩
        · rw [List.mem_singleton] at ha1_m; subst ha1_m
          exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · simp only [hxa, ↓reduceIte]
        rcases hx with ⟨hm', _⟩ | ⟨_, _, hne, _⟩
        · exact hmatch.1 x act' hm'
        · exact absurd hne.symm hxa
    · intro x en hcx hr hnm' hnu'
      by_cases hxa : x = a
      · subst hxa; exfalso; apply hnm'
        simp [_root_.Link.Calls.NdState.act, _root_.Link.Nd.Host.nudStep]
      · simp only [_root_.Link.Calls.NdState.unsendableBase, _root_.Link.Calls.NdState.act,
          _root_.Link.Calls.NdState.setEntry, _root_.Link.Nd.Host.nudStep, hxa, false_and, ↓reduceIte] at hcx ⊢
        exact hmatch.2 x en hcx hr
          (fun h => hnm' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)))
          (fun h => hnu' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)))
  refine ⟨hm_false m hm, ?_, hnd_own, hmatch'⟩
  intro hod; apply hnod; refine ⟨hod.1, ?_⟩
  rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
  · exact Or.inl h1
  · by_cases hxa : x = a
    · subst hxa; exfalso
      simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        _root_.Link.Nd.Host.nudStep] at hcx hcas
      subst hcx
      simp at hcas
    · right; left
      simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        _root_.Link.Nd.Host.nudStep, hxa, ↓reduceIte] at hcx hcas
      refine ⟨x, en', hcx, ?_⟩
      rcases hcas with h | ⟨hr, hnm', hnu', hlt⟩
      · exact Or.inl h
      · refine Or.inr ⟨hr, fun h => hnm' ?_, fun h => hnu' ?_, hlt⟩
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)
  · by_cases hxa : x = a
    · subst hxa; exfalso
      rcases hlt with ⟨hlt, -⟩ | ⟨hlt, -⟩ <;>
        (simp [_root_.Link.Calls.NdState.unsendableBase, _root_.Link.Calls.NdState.act,
          _root_.Link.Calls.NdState.setEntry, _root_.Link.Nd.Host.nudStep, hca] at hlt; omega)
    · right; right; left
      simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        _root_.Link.Nd.Host.nudStep, hxa, Ne.symm hxa, ↓reduceIte, List.mem_append, List.mem_filter,
        List.mem_map, Prod.mk.injEq, false_and, and_false, exists_false, or_false] at hmem
      exact ⟨x, act', hmem.1, by simpa [_root_.Link.Calls.NdState.unsendableBase, _root_.Link.Calls.NdState.Moved,
        _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, _root_.Link.Nd.Host.nudStep, hxa] using hlt⟩
  · right; right; right; left
    refine ⟨sol, hsol, hany, ?_, hlt⟩
    rcases hready with hu0 | hres
    · exact Or.inl hu0
    · right
      by_cases hxa : sol.ip.src = a
      · subst hxa
        simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          _root_.Link.Nd.Host.nudStep] at hres
      · simpa [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          _root_.Link.Nd.Host.nudStep, hxa] using hres
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

end LinkLayerTop
