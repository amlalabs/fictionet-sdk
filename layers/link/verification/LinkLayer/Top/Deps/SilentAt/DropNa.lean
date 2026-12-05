import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.SilentAt.Missed
import LinkLayer.Record.Clause.Calls

/-! # `silentAt_step_preserves_not_overdue`: dropping owed advertisements -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

/-- Dropping an advertisement whose destination did not resolve. -/
theorem silentAt_step_preserves_not_overdue_dropUnresolvedNa {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {t0 : Nat} {sol}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.dropUnresolvedNa t0 sol) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.dropUnresolvedNa t0 sol))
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
  replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep
  obtain ⟨pre, post, m, hstep⟩ := hstep
  have hona := hstep.owed_split
  have hm := hstep.missed
  obtain rfl := hstep.next
  refine ⟨hm_false m hm, ?_, hnd_own, hmatch⟩
  intro hod; apply hnod; refine ⟨hod.1, ?_⟩
  rcases hod.2 with h1 | h2 | h3 | ⟨x, hx, hrest⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · right; right; right; left; refine ⟨x, ?_, hrest⟩
    rw [hona]; simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- Expiring an unresolved anycast advertisement. -/
theorem silentAt_step_preserves_not_overdue_expireUnresolvedAnycastNa {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {t0 : Nat} {sol}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.expireUnresolvedAnycastNa t0 sol) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.expireUnresolvedAnycastNa t0 sol))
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
  replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep
  obtain ⟨pre, post, m, hstep⟩ := hstep
  have hona := hstep.owed_split
  have hm := hstep.missed
  obtain rfl := hstep.next
  refine ⟨hm_false m hm, ?_, hnd_own, hmatch⟩
  intro hod; apply hnod; refine ⟨hod.1, ?_⟩
  rcases hod.2 with h1 | h2 | h3 | ⟨x, hx, hrest⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · right; right; right; left; refine ⟨x, ?_, hrest⟩
    rw [hona]; simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

end LinkLayerTop
