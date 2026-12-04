import LinkLayer.Top.Deps.Macros

/-! # `silentAt_step_preserves_not_overdue`: a neighbor timer that changes no entry -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

/-- A neighbor timer whose result leaves `a`'s entry as it was and asks for nothing
creates no overdue timer and keeps owed solicitations matching the cache. -/
theorem silentAt_step_preserves_not_overdue_nud_same
    {c : _root_.Link.Calls.Config} {t : Nat} {q : _root_.Link.Calls.State} {a : Ip6} {ev : Event}
    (hnod : ¬ q.nd.Overdue c t) (hmatch : OwedNsMatchesCache q.nd) :
    let r := _root_.Link.Nd.Host.nudStep (q.nd.cache a) ev
    let n1 := (q.nd.setEntry t a r.1 false).act a r.2 c.maxOwedUp
    let n2 := match ev with
      | .retransTimeout _ => { n1 with since := fun x => if x = a then t else n1.since x }
      | _ => n1
    r = (q.nd.cache a, []) → ¬ n2.Overdue c t ∧ OwedNsMatchesCache n2 := by
  intro r n1 n2 hs
  have hsame : ∀ (hs : r = (q.nd.cache a, [])),
      (∀ x, n2.cache x = q.nd.cache x) ∧
      (∀ x, x ≠ a → n2.since x = q.nd.since x) ∧
      (n2.since a = q.nd.since a ∨ n2.since a = t) ∧
      n2.owedNs = q.nd.owedNs ∧ n2.owedNa = q.nd.owedNa := by
    intro hs
    have hc_eq : ∀ x, n2.cache x = q.nd.cache x := by
      intro x
      have h1 : n1.cache x = q.nd.cache x := by
        simp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hs]
        by_cases hxa : x = a <;> simp [hxa]
      cases ev <;> exact h1
    have hns_eq : n2.owedNs = q.nd.owedNs := by
      have h1 : n1.owedNs = q.nd.owedNs := by
        simp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hs,
          List.filter_nil, List.map_nil, List.append_nil]
        apply List.filter_eq_self.mpr
        intro ⟨x, act'⟩ hmem
        by_cases hxa : x = a
        · subst hxa
          obtain ⟨en, hce, hcas⟩ := hmatch x act' hmem
          rw [hce]
          rcases hcas with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;> simp [hr]
        · simp [hxa]
      cases ev <;> exact h1
    have hna_eq : n2.owedNa = q.nd.owedNa := by
      cases ev <;> simp [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hs, List.contains_nil]
    have hs_x : ∀ x, x ≠ a → n2.since x = q.nd.since x := by
      intro x hxa
      cases ev <;> simp [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hs, hxa]
    have hs_a : n2.since a = q.nd.since a ∨ n2.since a = t := by
      cases ev with
      | retransTimeout _ => exact Or.inr (by simp [n2])
      | _ =>
        left
        simp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hs, ↓reduceIte]
        cases hc0 : q.nd.cache a <;> simp
    exact ⟨hc_eq, hs_x, hs_a, hns_eq, hna_eq⟩
  have hfrom_same : r = (q.nd.cache a, []) → ¬ n2.Overdue c t ∧ OwedNsMatchesCache n2 := by
    intro hs
    obtain ⟨hc_eq, hs_x, hs_a, hns_eq, hna_eq⟩ := hsame hs
    refine ⟨?_, fun x act' hx => by rw [hc_eq]; exact hmatch x act' (hns_eq ▸ hx)⟩
    intro hod; apply hnod; refine ⟨by cases ev <;> exact hod.1, ?_⟩
    rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
    · exact Or.inl (by cases ev <;> exact h1)
    · rw [hc_eq] at hcx
      by_cases hxa : x = a
      · subst hxa
        rcases hs_a with hsa | hsa
        · right; left; refine ⟨x, en', hcx, ?_⟩
          rw [hsa, hns_eq] at hcas; cases ev <;> exact hcas
        · exfalso; rw [hsa] at hcas
          have hmax_le := Nat.le_max_left (t + q.nd.vars.retransTimer) q.nd.retransChangedAt
          rcases hcas with ⟨_, hlt⟩ | ⟨_, _, _, hlt⟩
          · omega
          · cases ev <;> (dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt; omega)
      · right; left; refine ⟨x, en', hcx, ?_⟩
        rw [hs_x x hxa, hns_eq] at hcas; cases ev <;> exact hcas
    · rw [hns_eq] at hmem
      by_cases hxa : x = a
      · subst hxa
        rcases hs_a with hsa | hsa
        · right; right; left; rw [hsa] at hlt; cases ev <;> exact ⟨x, act', hmem, hlt⟩
        · exfalso; rw [hsa] at hlt
          cases ev <;> (dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt; omega)
      · right; right; left; rw [hs_x x hxa] at hlt; cases ev <;> exact ⟨x, act', hmem, hlt⟩
    · right; right; right; left
      rw [hna_eq] at hsol
      have hready0 : _root_.Link.Nd.isUnspecified sol.ip.src = true ∨
          (q.nd.cache sol.ip.src).any (·.reach != .incomplete) = true := by
        rcases hready with hu0 | hres
        · exact Or.inl hu0
        · exact Or.inr (by rwa [hc_eq] at hres)
      exact ⟨sol, hsol, (by cases ev <;> exact hany), hready0, hlt⟩
    · obtain ⟨a5, d5, h5a, h5b⟩ := h5
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a5, d5, ?_, h5b⟩)))
      cases ev <;> simpa [n2, n1, hs, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using h5a
  exact hfrom_same hs

end LinkLayerTop
