import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.SilentAt.Missed
import LinkLayer.Top.Deps.SilentAt.NudBoth
import LinkLayer.Record.Clause.Calls

/-! # `silentAt_step_preserves_not_overdue`: neighbor timers -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

/-- A neighbor timer. -/
theorem silentAt_step_preserves_not_overdue_nud {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {t0 : Nat} {a : Ip6} {ev : Event}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.nud t0 a ev) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.nud t0 a ev))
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
  replace hstep := LinkStep.nud_iff.mp hstep
  obtain ⟨m, hstep⟩ := hstep
  have hev := hstep.kind
  have hm := hstep.missed
  obtain rfl := hstep.next
  let r := _root_.Link.Nd.Host.nudStep (q.nd.cache a) ev
  have hnud_both := silentAt_step_preserves_not_overdue_nud_both (t := t) hev hnod hmatch
  by_cases hfull : (r.2.contains .addressUnreachable &&
      c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length)) = true
  · simp only [r] at hfull
    simp only [_root_.Link.Calls.NdState.applyNud, hfull, ↓reduceIte]
    exact ⟨hm_false m hm, hnod, hnd_own, hmatch⟩
  · simp only [r] at hfull
    simp only [_root_.Link.Calls.NdState.applyNud, hfull, ↓reduceIte]
    by_cases hfailed : r.2.contains .addressUnreachable = true
    all_goals
      simp only [r] at hfailed
      simp only [hfailed, ↓reduceIte]
      cases ev <;>
        exact ⟨hm_false m hm, hnud_both.1, hnd_own, hnud_both.2⟩

end LinkLayerTop
