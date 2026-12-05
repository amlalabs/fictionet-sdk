import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.SilentAt.Missed
import LinkLayer.Record.Clause.Calls

/-! # `silentAt_step_preserves_not_overdue`: Neighbor Cache collection -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

/-- Collecting a Neighbor Cache entry. -/
theorem silentAt_step_preserves_not_overdue_collect {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {t0 : Nat} {a : Ip6}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.collect t0 a) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.collect t0 a))
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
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
    intro x act hx
    simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hx
    by_cases hxa : x = a
    · subst hxa; simp at hx
    · simp only [_root_.Link.Calls.NdState.setEntry, hxa, ↓reduceIte]
      exact hmatch x act hx.1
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
    · simp only [_root_.Link.Calls.NdState.setEntry, hxa, ↓reduceIte] at hlt
      exact ⟨x, act, hmem.1, hlt⟩
  · right; right; right; left
    refine ⟨sol, hsol, hany, ?_, hlt⟩
    rcases hready with hu0 | hres
    · exact Or.inl hu0
    · right
      by_cases hxa : sol.ip.src = a
      · subst hxa; simp [_root_.Link.Calls.NdState.setEntry] at hres
      · simpa [_root_.Link.Calls.NdState.setEntry, hxa] using hres
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

end LinkLayerTop
