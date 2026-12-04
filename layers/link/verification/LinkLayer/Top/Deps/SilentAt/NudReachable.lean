import LinkLayer.Top.Deps.Macros

/-! # `silentAt_step_preserves_not_overdue`: ReachableTimeout on a REACHABLE entry -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

/-- ReachableTimeout on a REACHABLE entry (it becomes STALE). -/
theorem silentAt_step_preserves_not_overdue_nud_reachable
    {c : _root_.Link.Calls.Config} {t : Nat} {q : _root_.Link.Calls.State} {a : Ip6} {en0 : Entry}
    (hnod : ¬ q.nd.Overdue c t) (hmatch : OwedNsMatchesCache q.nd)
    (hc0 : q.nd.cache a = some en0) (hr0 : en0.reach = .reachable) :
    let r := _root_.Link.Nd.Host.nudStep (q.nd.cache a) _root_.Link.Nd.Host.Event.reachableTimeout
    let n1 := (q.nd.setEntry t a r.1 false).act a r.2 c.maxOwedUp
    let n2 := match _root_.Link.Nd.Host.Event.reachableTimeout with
      | .retransTimeout _ => { n1 with since := fun x => if x = a then t else n1.since x }
      | _ => n1
    ¬ n2.Overdue c t ∧ OwedNsMatchesCache n2 := by
  intro r n1 n2
  have hr_eq : r = (some { en0 with reach := .stale }, []) := by
    simp [r, hc0, hr0, _root_.Link.Nd.Host.nudStep]
  refine ⟨?_, ?_⟩
  · intro hod; apply hnod; refine ⟨hod.1, ?_⟩
    rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
    · exact Or.inl h1
    · by_cases hxa : x = a
      · subst hxa; exfalso
        simp [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hcx
        subst hcx
        rcases hcas with ⟨h, _⟩ | ⟨h | h, _, _, _⟩ <;> cases h
      · right; left
        simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          hxa, ↓reduceIte] at hcx hcas
        refine ⟨x, en', hcx, ?_⟩
        rcases hcas with h | ⟨hr, hnm', hnu', hlt⟩
        · exact Or.inl h
        · exact Or.inr ⟨hr,
            fun h => hnm' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)),
            fun h => hnu' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)), hlt⟩
    · simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        List.filter_nil, List.map_nil, List.append_nil, List.mem_filter] at hmem hlt
      by_cases hxa : x = a
      · subst hxa; simp at hmem
      · simp only [hxa, ↓reduceIte] at hlt
        exact Or.inr (Or.inr (Or.inl ⟨x, act', hmem.1, hlt⟩))
    · right; right; right; left
      have hsol0 : sol ∈ q.nd.owedNa := by
        simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using hsol
      refine ⟨sol, hsol0, hany, ?_, hlt⟩
      rcases hready with hu0 | hres
      · exact Or.inl hu0
      · right
        by_cases hxa : sol.ip.src = a
        · subst hxa; simp [hc0, hr0]
        · simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa] using hres
    · obtain ⟨a5, d5, h5a, h5b⟩ := h5
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a5, d5, ?_, h5b⟩)))
      simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using h5a
  · intro x act' hx
    simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
      List.filter_nil, List.map_nil, List.append_nil, List.mem_filter] at hx ⊢
    by_cases hxa : x = a
    · subst hxa; simp at hx
    · simp only [hxa, ↓reduceIte]; exact hmatch x act' hx.1

end LinkLayerTop
