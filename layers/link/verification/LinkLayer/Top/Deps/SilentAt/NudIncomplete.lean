import LinkLayer.Top.Deps.Macros

/-! # `silentAt_step_preserves_not_overdue`: RetransTimeout on an INCOMPLETE entry -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

/-- RetransTimeout on an INCOMPLETE entry with solicitations left (another multicast solicitation is owed). -/
theorem silentAt_step_preserves_not_overdue_nud_incomplete_resend
    {c : _root_.Link.Calls.Config} {t : Nat} {q : _root_.Link.Calls.State} {a : Ip6} {en0 : Entry}
    (hnod : ¬ q.nd.Overdue c t) (hmatch : OwedNsMatchesCache q.nd)
    (hc0 : q.nd.cache a = some en0) (hr0 : en0.reach = .incomplete)
    (hlt3 : q.nd.sent a < _root_.Link.Nd.Host.maxMulticastSolicit) :
    let r := _root_.Link.Nd.Host.nudStep (q.nd.cache a) (_root_.Link.Nd.Host.Event.retransTimeout (q.nd.sent a))
    let n1 := (q.nd.setEntry t a r.1 false).act a r.2 c.maxOwedUp
    let n2 := match (_root_.Link.Nd.Host.Event.retransTimeout (q.nd.sent a)) with
      | .retransTimeout _ => { n1 with since := fun x => if x = a then t else n1.since x }
      | _ => n1
    ¬ n2.Overdue c t ∧ OwedNsMatchesCache n2 := by
  intro r n1 n2
  have hr_eq : r = (some en0, [.multicastNs]) := by
    simp [r, hc0, hr0, hlt3, _root_.Link.Nd.Host.nudStep]
  refine ⟨?_, ?_⟩
  · intro hod; apply hnod; refine ⟨hod.1, ?_⟩
    rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
    · exact Or.inl h1
    · by_cases hxa : x = a
      · subst hxa; exfalso
        simp only [n2, ↓reduceIte] at hcas
        have hmax_le := Nat.le_max_left (t + q.nd.vars.retransTimer) q.nd.retransChangedAt
        rcases hcas with ⟨_, hlt⟩ | ⟨_, _, _, hlt⟩
        · omega
        · dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt; omega
      · right; left
        simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          hxa, ↓reduceIte] at hcx hcas
        refine ⟨x, en', hcx, ?_⟩
        rcases hcas with h | ⟨hr, hnm', hnu', hlt⟩
        · exact Or.inl h
        · exact Or.inr ⟨hr,
            fun h => hnm' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)),
            fun h => hnu' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)), hlt⟩
    · by_cases hxa : x = a
      · subst hxa; exfalso; simp only [n2, ↓reduceIte] at hlt
        dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt
        omega
      · right; right; left
        simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          hxa, Ne.symm hxa, ↓reduceIte, List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq,
          false_and, and_false, exists_false, or_false] at hmem hlt
        exact ⟨x, act', hmem.1, hlt⟩
    · right; right; right; left
      have hsol0 : sol ∈ q.nd.owedNa := by
        simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] using hsol
      refine ⟨sol, hsol0, hany, ?_, hlt⟩
      rcases hready with hu0 | hres
      · exact Or.inl hu0
      · right
        by_cases hxa : sol.ip.src = a
        · subst hxa; simp [n2, n1, hr_eq, hr0, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hres
        · simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa] using hres
    · obtain ⟨a5, d5, h5a, h5b⟩ := h5
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a5, d5, ?_, h5b⟩)))
      simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using h5a
  · intro x act' hx
    simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
      List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq] at hx ⊢
    by_cases hxa : x = a
    · subst hxa; simp only [↓reduceIte]
      rcases hx with ⟨_, hcond⟩ | ⟨a1, ⟨ha1_m, _⟩, -, rfl⟩
      · cases act' <;> simp [hr0] at hcond
        exact ⟨en0, rfl, Or.inl ⟨rfl, hr0⟩⟩
      · rw [List.mem_singleton] at ha1_m; subst ha1_m
        exact ⟨en0, rfl, Or.inl ⟨rfl, hr0⟩⟩
    · simp only [hxa, ↓reduceIte]
      rcases hx with ⟨hm, _⟩ | ⟨_, _, hne, _⟩
      · exact hmatch x act' hm
      · exact absurd hne.symm hxa

/-- RetransTimeout on an INCOMPLETE entry with no solicitations left (resolution fails). -/
theorem silentAt_step_preserves_not_overdue_nud_incomplete_fail
    {c : _root_.Link.Calls.Config} {t : Nat} {q : _root_.Link.Calls.State} {a : Ip6} {en0 : Entry}
    (hnod : ¬ q.nd.Overdue c t) (hmatch : OwedNsMatchesCache q.nd)
    (hc0 : q.nd.cache a = some en0) (hr0 : en0.reach = .incomplete)
    (hlt3 : ¬ q.nd.sent a < _root_.Link.Nd.Host.maxMulticastSolicit) :
    let r := _root_.Link.Nd.Host.nudStep (q.nd.cache a) (_root_.Link.Nd.Host.Event.retransTimeout (q.nd.sent a))
    let n1 := (q.nd.setEntry t a r.1 false).act a r.2 c.maxOwedUp
    let n2 := match (_root_.Link.Nd.Host.Event.retransTimeout (q.nd.sent a)) with
      | .retransTimeout _ => { n1 with since := fun x => if x = a then t else n1.since x }
      | _ => n1
    ¬ n2.Overdue c t ∧ OwedNsMatchesCache n2 := by
  intro r n1 n2
  have hr_eq : r = (none, [.addressUnreachable]) := by
    simp [r, hc0, hr0, hlt3, _root_.Link.Nd.Host.nudStep]
  refine ⟨?_, ?_⟩
  · intro hod; apply hnod; refine ⟨hod.1, ?_⟩
    rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
    · exact Or.inl h1
    · by_cases hxa : x = a
      · subst hxa; simp [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hcx
      · right; left
        simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          hxa, ↓reduceIte] at hcx hcas
        refine ⟨x, en', hcx, ?_⟩
        rcases hcas with h | ⟨hr, hnm', hnu', hlt⟩
        · exact Or.inl h
        · exact Or.inr ⟨hr,
            fun h => hnm' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)),
            fun h => hnu' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)), hlt⟩
    · by_cases hxa : x = a
      · subst hxa; exfalso; simp only [n2, ↓reduceIte] at hlt
        dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt
        omega
      · right; right; left
        simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          hxa, Ne.symm hxa, ↓reduceIte, List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq,
          false_and, and_false, exists_false, or_false] at hmem hlt
        exact ⟨x, act', hmem.1, hlt⟩
    · right; right; right; left
      have hsol0 : sol ∈ q.nd.owedNa := by
        simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, List.contains_cons, beq_self_eq_true,
          Bool.true_or, ↓reduceIte, List.mem_filter] at hsol
        exact hsol.1
      refine ⟨sol, hsol0, hany, ?_, hlt⟩
      rcases hready with hu0 | hres
      · exact Or.inl hu0
      · right
        by_cases hxa : sol.ip.src = a
        · subst hxa; simp [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hres
        · simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa] using hres
    · obtain ⟨a5, d5, h5a, h5b⟩ := h5
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a5, d5, ?_, h5b⟩)))
      simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using h5a
  · intro x act' hx
    simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
      List.mem_append, List.mem_filter, List.mem_map] at hx ⊢
    by_cases hxa : x = a
    · subst hxa; simp at hx
    · simp only [hxa, ↓reduceIte]
      rcases hx with ⟨hm, _⟩ | ⟨_, _, hne⟩
      · exact hmatch x act' hm
      · exact absurd (congrArg Prod.fst hne).symm hxa

end LinkLayerTop
