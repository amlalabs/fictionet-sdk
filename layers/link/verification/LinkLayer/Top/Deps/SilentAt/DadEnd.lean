import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.SilentAt.Missed
import LinkLayer.Record.Clause.Calls

/-! # `silentAt_step_preserves_not_overdue`: the end of Duplicate Address Detection -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

/-- The end of an address's Duplicate Address Detection. -/
theorem silentAt_step_preserves_not_overdue_dadEnd {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {t0 : Nat} {a : Ip6}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.dadEnd t0 a) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.dadEnd t0 a))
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
  replace hstep := LinkStep.dadEnd_iff.mp hstep
  obtain ⟨d, n', m, hstep⟩ := hstep
  have htest := hstep.test_eq
  have hends := hstep.ends
  have hm := hstep.missed
  obtain rfl := hstep.next
  obtain ⟨own', reports, ⟨dis_f, -, hrep_eq, hown'_eq⟩, hn'_eq⟩ := hends
  dsimp only at hown'_eq hn'_eq
  have hdis_false : (reports.any fun | .duplicate _ d => d | _ => false) = false := by
    rw [hrep_eq]; simp [_root_.Link.Nd.Host.DadVerdict.report]
  have hmap_own' : own'.map (·.address) = q.nd.own.map (·.address) := by
    rw [hown'_eq, List.map_map]
    have hfn : ((fun x : _root_.Link.Nd.Host.OwnAddress => x.address) ∘
        fun o => if o.address = a then { o with status := .assigned false } else o) = (·.address) := by
      funext o; dsimp only [Function.comp_def]; by_cases hoa : o.address = a <;> simp [hoa]
    rw [hfn]
  have hm_f : m = false := hm_false m hm
  cases hdis0 : q.nd.ipv6Disabled with
  | true =>
    simp only [hrep_eq, _root_.Link.Nd.Host.DadVerdict.report, Option.toList_some,
      List.any_cons, List.any_nil, Bool.or_false, hdis0, Bool.true_or, ↓reduceIte] at hn'_eq
    subst hn'_eq
    refine ⟨by simp [hnm, hm_f], fun hod => by simp [_root_.Link.Calls.NdState.Overdue] at hod,
      ?_, fun _ _ hx => by simp at hx⟩
    have hnd' : (own'.map (·.address)).Nodup := by rw [hmap_own']; exact hnd_own
    exact hnd'.sublist ((List.filter_sublist).map _)
  | false =>
    simp only [hrep_eq, _root_.Link.Nd.Host.DadVerdict.report, Option.toList_some,
      List.any_cons, List.any_nil, Bool.or_false, hdis0, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hn'_eq
    subst hn'_eq
    refine ⟨by simp [hnm, hm_f], ?_, by simpa [hmap_own'] using hnd_own, hmatch⟩
    intro hod; apply hnod; refine ⟨hdis0, ?_⟩
    rcases hod.2 with ⟨x, d', htx, hcas⟩ | h2 | h3 | ⟨sol, hsol, hany, hready, hlt⟩ | h5
    · left
      have htx0 : q.nd.test x = some d' := by
        dsimp only [_root_.Link.Calls.NdState.test] at htx ⊢
        rw [hown'_eq, List.findSome?_map] at htx
        by_cases hxa : x = a
        · exfalso
          rw [List.findSome?_eq_some_iff] at htx
          obtain ⟨_, o, _, -, ho, -⟩ := htx
          dsimp only [Function.comp_def] at ho
          by_cases hoa : o.address = a
          · simp [hoa, hxa] at ho
          · simp [hoa, show o.address ≠ x from fun h => hoa (h.trans hxa)] at ho
        · rw [← htx]; congr 1
          funext o; dsimp only [Function.comp_def]
          by_cases hoa : o.address = a
          · simp [hoa, Ne.symm hxa]
          · simp [hoa]
      exact ⟨x, d', htx0, hcas⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · right; right; right; left
      refine ⟨sol, hsol, ?_, hready, hlt⟩
      rw [hown'_eq, List.any_map] at hany
      rw [List.any_eq_true] at hany ⊢
      obtain ⟨o, ho, hp⟩ := hany
      refine ⟨o, ho, ?_⟩
      by_cases hoa : o.address = a <;> simpa [Function.comp_def, hoa] using hp
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

end LinkLayerTop
