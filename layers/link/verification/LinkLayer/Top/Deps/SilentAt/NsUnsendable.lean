import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.SilentAt.Missed
import LinkLayer.Record.Clause.Calls

/-! # `silentAt_step_preserves_not_overdue`: an owed solicitation that cannot be sent -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

/-- An owed solicitation that cannot be sent. -/
theorem silentAt_step_preserves_not_overdue_nsUnsendable {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {t0 : Nat} {target : Ip6} {act}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.nsUnsendable t0 target act) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.nsUnsendable t0 target act))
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
  replace hstep := LinkStep.nsUnsendable_iff.mp hstep
  obtain ⟨m, hstep⟩ := hstep
  have hm := hstep.missed
  obtain rfl := hstep.next
  have hmatch' : OwedNsMatchesCache
      { q.nd with
        owedNs := q.nd.owedNs.erase (target, act),
        sent := fun x => if x = target then q.nd.sent x + 1 else q.nd.sent x,
        since := fun x => if x = target then t else q.nd.since x,
        missedDeadline := m } :=
    fun x act' hx => hmatch x act' (List.mem_of_mem_erase hx)
  refine ⟨hm_false m hm, ?_, hnd_own, hmatch'⟩
  intro hod; apply hnod; refine ⟨hod.1, ?_⟩
  rcases hod.2 with h1 | ⟨a, en, hc, hcas⟩ | ⟨a, act', hmem, hlt⟩ | h4 | h5
  · exact Or.inl h1
  · right; left; refine ⟨a, en, hc, ?_⟩
    by_cases hat : a = target
    · subst hat
      have hmax_le := Nat.le_max_left (t + q.nd.vars.retransTimer) q.nd.retransChangedAt
      rcases hcas with ⟨_, hlt⟩ | ⟨_, _, _, hlt⟩ <;> (simp only [↓reduceIte] at hlt; omega)
    · rcases hcas with ⟨hr, hlt⟩ | ⟨hr, hnm', hnu', hlt⟩
      · simp only [hat, ↓reduceIte] at hlt; exact Or.inl ⟨hr, hlt⟩
      · simp only [hat, ↓reduceIte] at hlt
        refine Or.inr ⟨hr, fun h => hnm' ?_, fun h => hnu' ?_, hlt⟩
        · exact (List.mem_erase_of_ne (fun e => hat (congrArg Prod.fst e))).mpr h
        · exact (List.mem_erase_of_ne (fun e => hat (congrArg Prod.fst e))).mpr h
  · right; right; left
    by_cases hat : a = target
    · subst hat; simp only [↓reduceIte] at hlt
      omega
    · simp only [hat, ↓reduceIte] at hlt
      exact ⟨a, act', List.mem_of_mem_erase hmem, hlt⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

end LinkLayerTop
