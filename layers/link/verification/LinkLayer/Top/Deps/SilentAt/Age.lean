import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.SilentAt.Missed
import LinkLayer.Record.Clause.Calls

/-! # `silentAt_step_preserves_not_overdue`: address aging -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

/-- Aging the interface's addresses. -/
theorem silentAt_step_preserves_not_overdue_age {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {t0 : Nat} {own'} {reports}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.age t0 own' reports) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.age t0 own' reports))
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  have ha := hsil.above_nil
  have ht := hsil.time_eq
  have hm_false : ∀ m, _root_.Link.Calls.missedAt c q.nd t m → m = false :=
    silentAt_step_preserves_not_overdue_missed hnm hnod
  have ht0 : t0 = t := by
    rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
    exact h
  subst t0
  replace hstep := LinkStep.age_iff.mp hstep
  obtain ⟨m, hstep⟩ := hstep
  obtain ⟨hown', -⟩ := hstep.ages
  have hm := hstep.missed
  obtain rfl := hstep.next
  have hage_addr : ∀ o o', (_root_.Link.Nd.Host.age t o).1 = some o' →
      o'.address = o.address ∧ o'.anycast = o.anycast ∧
      (∀ d, o'.status = .tentative d → o.status = .tentative d) := by
    intro o o' ho'
    unfold _root_.Link.Nd.Host.age at ho'
    cases hs : _root_.Link.Nd.Host.addressState t o.validUntil o.preferredUntil <;>
      cases hst : o.status with
      | tentative _ =>
        simp only [hs, hst, Prod.fst, Option.some.injEq, reduceCtorEq] at ho'
        try (cases ho'; exact ⟨rfl, rfl, fun _ h => by simp [hst] at h ⊢; exact h⟩)
      | assigned dep =>
        cases dep <;> simp only [hs, hst, Prod.fst, Option.some.injEq, reduceCtorEq] at ho'
        all_goals cases ho'
        all_goals exact ⟨rfl, rfl, fun _ h => by first | cases h | (rw [hst] at h; cases h)⟩
  have hnd_own' : (own'.map (·.address)).Nodup := by
    rw [hown']
    have hgen : ∀ (os : List _root_.Link.Nd.Host.OwnAddress), (os.map (·.address)).Nodup →
        ((os.filterMap fun o => (_root_.Link.Nd.Host.age t o).1).map (·.address)).Nodup := by
      intro os hos
      induction os with
      | nil => simp
      | cons o os ih =>
        simp only [List.map_cons, List.nodup_cons] at hos
        have ih' := ih hos.2
        simp only [List.filterMap_cons]
        cases ha : (_root_.Link.Nd.Host.age t o).1 with
        | none => exact ih'
        | some o' =>
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih'⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨y, hy, hy_addr⟩ := hmem
          rw [List.mem_filterMap] at hy
          obtain ⟨x, hx, hfx⟩ := hy
          have h1 := (hage_addr o o' ha).1
          have h2 := (hage_addr x y hfx).1
          apply hos.1
          rw [List.mem_map]
          exact ⟨x, hx, by rw [← h2, hy_addr, h1]⟩
    exact hgen q.nd.own hnd_own
  refine ⟨hm_false m hm, ?_, hnd_own', hmatch⟩
  intro hod; apply hnod; refine ⟨hod.1, ?_⟩
  rcases hod.2 with ⟨x, d, htx, hcas⟩ | h2 | h3 | ⟨sol, hsol, hany, hready, hlt⟩ | h5
  · left
    have htx0 : q.nd.test x = some d := by
      unfold _root_.Link.Calls.NdState.test at htx ⊢
      rw [hown'] at htx
      have hgen : ∀ (os : List _root_.Link.Nd.Host.OwnAddress),
          (os.filterMap fun o => (_root_.Link.Nd.Host.age t o).1).findSome?
            (fun o => if o.address = x then match o.status with | .tentative d => some d | .assigned _ => none else none) = some d →
          (os.map (·.address)).Nodup →
          os.findSome? (fun o => if o.address = x then match o.status with | .tentative d => some d | .assigned _ => none else none) = some d := by
        intro os htx' hos
        induction os with
        | nil => simp at htx'
        | cons o os ih =>
          simp only [List.map_cons, List.nodup_cons] at hos
          simp only [List.filterMap_cons] at htx'
          cases ha : (_root_.Link.Nd.Host.age t o).1 with
          | none =>
            rw [ha] at htx'
            have hrec := ih htx' hos.2
            simp only [List.findSome?_cons]
            by_cases hoa : o.address = x
            · exfalso
              rw [List.findSome?_eq_some_iff] at hrec
              obtain ⟨_, o2, _, hos', ho2, -⟩ := hrec
              have h2 : o2.address = x := by split at ho2; assumption; cases ho2
              apply hos.1; rw [List.mem_map]
              exact ⟨o2, by rw [hos']; simp, h2.trans hoa.symm⟩
            · simp [hoa, hrec]
          | some o' =>
            rw [ha] at htx'
            obtain ⟨h1, -, h3⟩ := hage_addr o o' ha
            simp only [List.findSome?_cons] at htx' ⊢
            by_cases hoa : o.address = x
            · rw [h1] at htx'; simp only [hoa, ↓reduceIte] at htx' ⊢
              cases hst' : o'.status with
              | tentative d' =>
                rw [hst'] at htx'; cases htx'
                rw [h3 d hst']
              | assigned _ =>
                rw [hst'] at htx'
                exfalso
                have hrec := ih htx' hos.2
                rw [List.findSome?_eq_some_iff] at hrec
                obtain ⟨_, o2, _, hos', ho2, -⟩ := hrec
                have h2 : o2.address = x := by split at ho2; assumption; cases ho2
                apply hos.1; rw [List.mem_map]
                exact ⟨o2, by rw [hos']; simp, h2.trans hoa.symm⟩
            · rw [h1] at htx'; simp only [hoa, ↓reduceIte] at htx' ⊢
              exact ih htx' hos.2
      exact hgen q.nd.own htx hnd_own
    exact ⟨x, d, htx0, hcas⟩
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · right; right; right; left
    have hsol0 : sol ∈ q.nd.owedNa := (List.mem_filter.mp hsol).1
    have hany0 : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true := by
      rw [hown', List.any_eq_true] at hany
      obtain ⟨o', ho', hp⟩ := hany
      rw [List.mem_filterMap] at ho'
      obtain ⟨o, ho, hfo⟩ := ho'
      obtain ⟨h1, h2, -⟩ := hage_addr o o' hfo
      rw [List.any_eq_true]
      exact ⟨o, ho, by simpa [h1, h2] using hp⟩
    exact ⟨sol, hsol0, hany0, hready, hlt⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

end LinkLayerTop
