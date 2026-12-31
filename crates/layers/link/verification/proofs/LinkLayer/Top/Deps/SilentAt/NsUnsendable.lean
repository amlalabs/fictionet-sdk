import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Deps.Clock
import LinkLayer.Top.Deps.SilentAt.Missed
import LinkLayer.Record.Clause.Calls

/-! # `silentAt_step_preserves_not_overdue`: an owed solicitation that cannot be sent -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

/-- An owed solicitation that cannot be sent. -/
theorem silentAt_step_preserves_not_overdue_nsUnsendable {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {t0 : Nat} {target : Ip6} {act}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.nsUnsendable t0 target act) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.nsUnsendable t0 target act))
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ Late c q.nd t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ Late c q'.nd t ∧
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
  have howed := hstep.owed
  obtain rfl := hstep.next
  refine ⟨hm_false m hm, fun late => hnod (late_after_refresh_since late), hnd_own, hmatch.1, ?_⟩
  intro a en hca hr hnm' hnu'
  by_cases hat : a = target
  · subst hat
    obtain ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := hmatch.1 a act howed
    · exact absurd howed hnm'
    · exact absurd howed hnu'
  · simp only [hat, ↓reduceIte]
    exact hmatch.2 a en hca hr hnm' hnu'

end LinkLayerTop
