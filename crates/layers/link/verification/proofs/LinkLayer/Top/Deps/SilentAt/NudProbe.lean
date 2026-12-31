import LinkLayer.Top.Deps.Clock

/-! # `silentAt_step_preserves_not_overdue`: RetransTimeout on a PROBE entry -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

/-- RetransTimeout on a PROBE entry with probes left (another unicast solicitation is owed). -/
theorem silentAt_step_preserves_not_overdue_nud_probe_resend
    {c : _root_.Link.Calls.Config} {t : Nat} {q : _root_.Link.Calls.State} {a : Ip6} {en0 : Entry}
    (hnod : ¬ Late c q.nd t) (hmatch : OwedNsMatchesCache q.nd)
    (hc0 : q.nd.cache a = some en0) (hr0 : en0.reach = .probe)
    (hlt3 : q.nd.sent a < _root_.Link.Nd.Host.maxUnicastSolicit) :
    let r := _root_.Link.Nd.Host.nudStep (q.nd.cache a) (_root_.Link.Nd.Host.Event.retransTimeout (q.nd.sent a))
    let n1 := (q.nd.setEntry t a r.1 false).act a r.2 c.maxOwedUp
    let n2 := match (_root_.Link.Nd.Host.Event.retransTimeout (q.nd.sent a)) with
      | .retransTimeout _ => { n1 with since := fun x => if x = a then t else n1.since x }
      | _ => n1
    ¬ Late c n2 t ∧ OwedNsMatchesCache n2 := by
  intro r n1 n2
  have hr_eq : r = (some en0, [.unicastNs]) := by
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
      · subst hxa
        rcases hlt with ⟨hlt, -⟩ | ⟨hlt1, hlt2⟩
        · exfalso; simp only [n2, ↓reduceIte] at hlt
          dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt
          omega
        · have hub : n2.unsendableBase x = q.nd.unsendableBase x := by
            simp [n2, n1, hr_eq, hc0, _root_.Link.Calls.NdState.unsendableBase,
              _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          rw [hub] at hlt1 hlt2
          by_cases hmem0 : (x, act') ∈ q.nd.owedNs
          · exact Or.inr (Or.inr (Or.inl ⟨x, act', hmem0, Or.inr ⟨hlt1, hlt2⟩⟩))
          · have hact_u : act' = .unicastNs := by
              simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨hm0, -⟩ | ⟨a1, ⟨ha1, -⟩, -, rfl⟩
              · exact absurd hm0 hmem0
              · rw [List.mem_singleton] at ha1; exact ha1
            subst hact_u
            have hnm0 : (x, .multicastNs) ∉ q.nd.owedNs := fun hm => by
              obtain ⟨en', hce', ⟨-, hi⟩ | ⟨hc, -⟩⟩ := hmatch.1 x .multicastNs hm
              · rw [hc0] at hce'; cases hce'; rw [hr0] at hi; cases hi
              · cases hc
            have hle := hmatch.2 x en0 hc0 (Or.inr hr0) hnm0 hmem0
            have h3 : _root_.Link.Nd.Host.maxMulticastSolicit = 3 := rfl
            dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt1
            rw [h3] at hlt1
            exact Or.inr (Or.inl ⟨x, en0, hc0, Or.inr ⟨Or.inr hr0, hnm0, hmem0, by omega⟩⟩)
      · right; right; left
        simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          hxa, Ne.symm hxa, ↓reduceIte, List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq,
          false_and, and_false, exists_false, or_false] at hmem
        exact ⟨x, act', hmem.1, by simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.unsendableBase,
          _root_.Link.Calls.NdState.Moved, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa] using hlt⟩
    · right; right; right; left
      have hsol0 : sol ∈ q.nd.owedNa := by
        simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] using hsol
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
  · refine ⟨?_, ?_⟩
    · intro x act' hx
      simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq] at hx ⊢
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte]
        rcases hx with ⟨_, hcond⟩ | ⟨a1, ⟨ha1_m, _⟩, -, rfl⟩
        · cases act' <;> simp [hr0] at hcond
          exact ⟨en0, rfl, Or.inr ⟨rfl, hr0⟩⟩
        · rw [List.mem_singleton] at ha1_m; subst ha1_m
          exact ⟨en0, rfl, Or.inr ⟨rfl, hr0⟩⟩
      · simp only [hxa, ↓reduceIte]
        rcases hx with ⟨hm, _⟩ | ⟨_, _, hne, _⟩
        · exact hmatch.1 x act' hm
        · exact absurd hne.symm hxa
    · intro x en hcx hr hnm' hnu'
      by_cases hxa : x = a
      · subst hxa; exfalso; apply hnu'
        simp [n2, n1, hr_eq, _root_.Link.Calls.NdState.act]
      · simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.unsendableBase, _root_.Link.Calls.NdState.act,
          _root_.Link.Calls.NdState.setEntry, hxa, false_and, ↓reduceIte] at hcx ⊢
        exact hmatch.2 x en hcx hr
          (fun h => hnm' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)))
          (fun h => hnu' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)))

/-- RetransTimeout on a PROBE entry with no probes left (the entry is deleted). -/
theorem silentAt_step_preserves_not_overdue_nud_probe_drop
    {c : _root_.Link.Calls.Config} {t : Nat} {q : _root_.Link.Calls.State} {a : Ip6} {en0 : Entry}
    (hnod : ¬ Late c q.nd t) (hmatch : OwedNsMatchesCache q.nd)
    (hc0 : q.nd.cache a = some en0) (hr0 : en0.reach = .probe)
    (hlt3 : ¬ q.nd.sent a < _root_.Link.Nd.Host.maxUnicastSolicit) :
    let r := _root_.Link.Nd.Host.nudStep (q.nd.cache a) (_root_.Link.Nd.Host.Event.retransTimeout (q.nd.sent a))
    let n1 := (q.nd.setEntry t a r.1 false).act a r.2 c.maxOwedUp
    let n2 := match (_root_.Link.Nd.Host.Event.retransTimeout (q.nd.sent a)) with
      | .retransTimeout _ => { n1 with since := fun x => if x = a then t else n1.since x }
      | _ => n1
    ¬ Late c n2 t ∧ OwedNsMatchesCache n2 := by
  intro r n1 n2
  have hr_eq : r = (none, []) := by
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
      · subst hxa; exfalso
        simp [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hmem
      · right; right; left
        simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          hxa, ↓reduceIte, List.filter_nil, List.map_nil, List.append_nil, List.mem_filter] at hmem
        exact ⟨x, act', hmem.1, by simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.unsendableBase,
          _root_.Link.Calls.NdState.Moved, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa] using hlt⟩
    · right; right; right; left
      have hsol0 : sol ∈ q.nd.owedNa := by
        simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using hsol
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
  · refine ⟨?_, ?_⟩
    · intro x act' hx
      simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        List.filter_nil, List.map_nil, List.append_nil, List.mem_filter] at hx ⊢
      by_cases hxa : x = a
      · subst hxa; simp at hx
      · simp only [hxa, ↓reduceIte]; exact hmatch.1 x act' hx.1
    · intro x en hcx hr hnm' hnu'
      by_cases hxa : x = a
      · subst hxa; simp [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hcx
      · simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.unsendableBase, _root_.Link.Calls.NdState.act,
          _root_.Link.Calls.NdState.setEntry, hxa, false_and, ↓reduceIte] at hcx ⊢
        exact hmatch.2 x en hcx hr
          (fun h => hnm' (by simp [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, h, hxa]))
          (fun h => hnu' (by simp [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, h, hxa]))

end LinkLayerTop
